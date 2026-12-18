// Bare core Wasm only. No WASI, filesystem, clock or network imports.
use crate::abi::{Effects, OnError, Output, Scratch};
use anyhow::{Context, Result, bail, ensure};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use wasmparser::{Operator, Parser, Payload};
use wasmtime::{Config, Engine, ExternType, Linker, Memory, MemoryType, Module, Store, Val};

pub fn digest(data: &[u8]) -> String {
    Sha256::digest(data)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

const BUFFER_FUEL: u64 = 1_000_000_000_000;

pub struct Candidate {
    engine: Engine,
    modules: Vec<(String, Module)>,
    pub hashes: BTreeMap<String, String>,
}

impl Candidate {
    pub fn load(
        root: &str,
        deps: &BTreeMap<String, Vec<String>>,
        mut read: impl FnMut(&str) -> Result<Vec<u8>>,
    ) -> Result<Self> {
        let mut candidate = Self {
            engine: Engine::new(Config::new().consume_fuel(true))?,
            modules: vec![],
            hashes: BTreeMap::new(),
        };
        candidate.visit(root, deps, &mut read)?;
        Ok(candidate)
    }

    fn visit(
        &mut self,
        id: &str,
        deps: &BTreeMap<String, Vec<String>>,
        read: &mut impl FnMut(&str) -> Result<Vec<u8>>,
    ) -> Result<()> {
        if self.modules.iter().any(|(name, _)| name == id) {
            return Ok(());
        }
        ensure!(!self.hashes.contains_key(id), "cyclic import {id}");
        let bytes = read(id).with_context(|| format!("loading {id}"))?;
        self.hashes.insert(id.into(), digest(&bytes));
        let module = Module::new(&self.engine, &bytes)?;
        for section in Parser::new(0).parse_all(&bytes) {
            match section? {
                Payload::StartSection { .. }
                | Payload::MemorySection(_)
                | Payload::TableSection(_) => {
                    bail!("{id}: forbidden start, private memory or table")
                }
                Payload::CodeSectionEntry(body) => {
                    for op in body.get_operators_reader()? {
                        ensure!(
                            !matches!(op?, Operator::MemoryGrow { .. }),
                            "{id}: memory growth forbidden"
                        );
                    }
                }
                _ => {}
            }
        }
        let mut memory = false;
        for import in module.imports() {
            let provider = import.module();
            match import.ty() {
                ExternType::Memory(ty) => {
                    ensure!(
                        !memory
                            && provider == "env"
                            && import.name() == "memory"
                            && !ty.is_64()
                            && !ty.is_shared()
                            && ty.minimum() == 65536
                            && ty.maximum() == Some(65536),
                        "{id}: invalid memory import"
                    );
                    memory = true;
                }
                ExternType::Func(_) => {
                    ensure!(
                        deps[id].iter().any(|d| d == provider),
                        "{id}: undeclared import {provider}"
                    );
                    self.visit(provider, deps, read)?;
                }
                _ => bail!("{id}: unsupported import"),
            }
        }
        ensure!(id != "verifier" || memory, "verifier requires env.memory");
        self.modules.push((id.into(), module));
        Ok(())
    }

    fn root(&self) -> &Module {
        &self.modules.last().unwrap().1
    }
    pub fn has(&self, export: &str) -> bool {
        self.root().get_export(export).is_some()
    }
    pub fn validate_exports(&self, names: &BTreeSet<&str>, pure: bool) -> Result<()> {
        if pure {
            ensure!(self.root().imports().len() == 0, "pure module has imports");
        }
        for e in self.root().exports() {
            ensure!(
                names.contains(e.name()) && matches!(e.ty(), ExternType::Func(_)),
                "unexpected export {}",
                e.name()
            );
        }
        Ok(())
    }

    fn resolve(
        &self,
        store: &mut Store<()>,
        mut linker: Linker<()>,
        export: &str,
    ) -> Result<wasmtime::Func> {
        for (name, module) in &self.modules {
            let instance = linker.instantiate(&mut *store, module)?;
            linker.instance(&mut *store, name, instance)?;
        }
        let name = &self.modules.last().unwrap().0;
        linker
            .get(&mut *store, name, export)?
            .into_func()
            .context("missing export")
    }

    // Invoke the raw ABI without dereferencing a possibly invalid guest region.
    pub fn check_error(&self, export: &str, regions: &[[u32; 2]], expected: i32) -> Result<()> {
        self.check_layout(export, regions, expected, &[], &[], None)
    }

    pub fn check_layout(
        &self,
        export: &str,
        regions: &[[u32; 2]],
        expected: i32,
        inputs: &[Vec<u8>],
        answer: &[u8],
        effects: Option<Effects>,
    ) -> Result<()> {
        ensure!(regions.len() >= 2, "missing output and scratch");
        ensure!(
            self.root()
                .imports()
                .any(|i| matches!(i.ty(), ExternType::Memory(_))),
            "buffer export requires env.memory"
        );
        let mut store = Store::new(&self.engine, ());
        store.set_fuel(BUFFER_FUEL)?;
        let mut linker = Linker::new(&self.engine);
        let memory = Memory::new(&mut store, MemoryType::new(65536, Some(65536)))?;
        linker.define(&store, "env", "memory", memory)?;
        let function = self.resolve(&mut store, linker, export)?;
        let mut args = Vec::new();
        // Mark adjacent bytes too, so clearing padding is observable.
        for &[start, len] in regions {
            let start = start as usize;
            let end = (start + len as usize).min(memory.data_size(&store));
            let data = memory.data_mut(&mut store);
            let limit = (end + 8).min(data.len());
            data[start.saturating_sub(8)..start].fill(0xc3);
            data[end..limit].fill(0x3c);
        }
        for &[start, len] in regions {
            args.extend([start, len].map(|n| Val::I32(n as i32)));
            // Seed both ends so even a store of zero can be observed. Clip
            // host writes to memory, keeping the original Wasm arguments.
            let start = start as usize;
            let end = (start + len as usize).min(memory.data_size(&store));
            let bytes = &mut memory.data_mut(&mut store)[start..end];
            let n = bytes.len().min(64);
            bytes[..n].fill(0xa5);
            let tail = bytes.len() - n;
            bytes[tail..].fill(0x5a);
        }
        for (input, &[start, len]) in inputs.iter().zip(regions) {
            if input.len() == len as usize
                && start as usize + input.len() <= memory.data_size(&store)
            {
                memory.write(&mut store, start as usize, input)?;
            }
        }
        // Snapshot only populated pages, but compare every page, including
        // memory outside all declared regions. No second 4 GiB allocation.
        const ZERO: &[u8] = &[0; 65536];
        let before: Vec<_> = memory
            .data(&store)
            .chunks_exact(ZERO.len())
            .map(|page| (page != ZERO).then(|| page.to_vec()))
            .collect();
        let mut result = [Val::I32(0)];
        function.call(&mut store, &args, &mut result)?;
        let actual = result[0].i32().context("expected i32")?;
        ensure!(
            actual == expected,
            "expected ABI status {expected}, got {actual}"
        );
        let mut writable = Vec::new();
        if actual >= 0 {
            let policy = effects.context("missing memory effects")?;
            let [out, capacity] = regions[regions.len() - 2];
            let [scratch, size] = regions[regions.len() - 1];
            ensure!(actual as u32 <= capacity, "result exceeds output capacity");
            let start = out as usize;
            ensure!(
                memory.data(&store).get(start..start + actual as usize) == Some(answer),
                "output differs from upstream"
            );
            let allowed = if policy.output == Output::Capacity {
                capacity
            } else {
                actual as u32
            };
            writable.push(start..start + allowed as usize);
            if policy.scratch == Scratch::Writable {
                writable.push(scratch as usize..scratch as usize + size as usize);
            }
        } else if effects.is_some_and(|p| p.on_error == OnError::WithinBuffers) {
            for &[start, size] in &regions[regions.len() - 2..] {
                let end = start as usize + size as usize;
                if end <= memory.data_size(&store) {
                    writable.push(start as usize..end);
                }
            }
        }
        for (i, (page, old)) in memory
            .data(&store)
            .chunks_exact(ZERO.len())
            .zip(before)
            .enumerate()
        {
            let old = old.as_deref().unwrap_or(ZERO);
            if page != old {
                for (offset, (a, b)) in page.iter().zip(old).enumerate() {
                    let index = i * ZERO.len() + offset;
                    if a == b {
                        continue;
                    }
                    let input = regions[..regions.len() - 2].iter().any(|&[start, size]| {
                        (start as usize..start as usize + size as usize).contains(&index)
                    });
                    if input || !writable.iter().any(|range| range.contains(&index)) {
                        bail!("memory changed at byte {index} outside permitted writes");
                    }
                }
            }
        }
        Ok(())
    }

    // Each input gets fresh instances. Providers are instantiated once, in dependency order.
    pub fn call(
        &self,
        export: &str,
        inputs: &[Vec<u8>],
        guards: Option<(Effects, usize)>,
    ) -> Result<(Vec<u8>, u64)> {
        let mut store = Store::new(&self.engine, ());
        let scalar = guards.is_none();
        store.set_fuel(if scalar { 10_000_000 } else { BUFFER_FUEL })?;
        let mut linker = Linker::new(&self.engine);
        let mut args = vec![];
        let mut output = 0usize;
        let mut regions = vec![];
        const SIZE: usize = 1usize << 32;
        const LIMIT: usize = 8 << 20;
        let mut memory = None;
        let mut protected = vec![];
        if scalar {
            for word in inputs {
                args.push(Val::I64(i64::from_le_bytes(word.as_slice().try_into()?)));
            }
        } else {
            let mem = Memory::new(&mut store, MemoryType::new(65536, Some(65536)))?;
            linker.define(&store, "env", "memory", mem)?;
            for data in inputs {
                ensure!(
                    data.len() < SIZE && output + data.len() <= SIZE,
                    "invalid input region"
                );
                mem.write(&mut store, output, data)?;
                args.extend([Val::I32(output as i32), Val::I32(data.len() as i32)]);
                regions.push(output..output + data.len());
                output += data.len().next_multiple_of(8);
            }
            let scratch = output + LIMIT;
            ensure!(scratch < SIZE, "no scratch space");
            args.extend([output, LIMIT, scratch, SIZE - scratch].map(|x| Val::I32(x as i32)));
            memory = Some(mem);
        }
        let function = self.resolve(&mut store, linker, export)?;
        let mut result = [Val::I32(0)];
        // Keep ordinary generated cases cheap. Full page comparisons run on
        // the layout probes, including the exact upper address boundary.
        if let Some((policy, expected_len)) = guards {
            let data = memory
                .as_ref()
                .context("expected buffer memory")?
                .data_mut(&mut store);
            let scratch = output + LIMIT;
            if policy.output == Output::ReturnedLength {
                ensure!(expected_len <= LIMIT, "answer exceeds output budget");
                let tail = output + expected_len;
                protected.push(tail..(tail + 64).min(scratch));
                protected.push(tail.max(scratch - 64)..scratch);
            }
            if policy.scratch == Scratch::Preserve {
                protected.push(scratch..(scratch + 64).min(SIZE));
                protected.push(scratch.max(SIZE - 64)..SIZE);
            }
            for range in &protected {
                data[range.clone()].fill(0xa5);
            }
        }
        let before = store.get_fuel()?;
        function.call(&mut store, &args, &mut result)?;
        let used = before - store.get_fuel()?;
        if scalar {
            let bytes = result[0]
                .i64()
                .context("expected i64")?
                .to_le_bytes()
                .to_vec();
            return Ok((bytes, used));
        }
        let length = result[0].i32().context("expected i32")?;
        ensure!(
            (0..=LIMIT as i32).contains(&length),
            "invalid result length or resource error {length}"
        );
        let data = memory.unwrap().data(&store);
        for range in protected {
            ensure!(
                data[range.clone()].iter().all(|&b| b == 0xa5),
                "modified protected buffer near byte {}",
                range.start
            );
        }
        let mut prev = 0;
        for (range, input) in regions.into_iter().zip(inputs) {
            ensure!(
                &data[range.clone()] == input && data[prev..range.start].iter().all(|&b| b == 0),
                "write outside output/scratch"
            );
            prev = range.end;
        }
        ensure!(
            data[prev..output].iter().all(|&b| b == 0),
            "write into padding"
        );
        Ok((data[output..output + length as usize].to_vec(), used))
    }
}
