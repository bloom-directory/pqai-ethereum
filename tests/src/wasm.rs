// Bare core Wasm only. No WASI, filesystem, clock or network imports.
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

    // Each input gets fresh instances. Providers are instantiated once, in dependency order.
    pub fn call(&self, export: &str, inputs: &[Vec<u8>], scalar: bool) -> Result<Vec<u8>> {
        let mut store = Store::new(&self.engine, ());
        store.set_fuel(if scalar {
            10_000_000
        } else {
            1_000_000_000_000
        })?;
        let mut linker = Linker::new(&self.engine);
        let mut args = vec![];
        let mut output = 0usize;
        let mut regions = vec![];
        const SIZE: usize = 1usize << 32;
        const LIMIT: usize = 8 << 20;
        let mut memory = None;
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
        for (name, module) in &self.modules {
            let instance = linker.instantiate(&mut store, module)?;
            linker.instance(&mut store, name, instance)?;
        }
        let name = &self.modules.last().unwrap().0;
        let function = linker
            .get(&mut store, name, export)?
            .into_func()
            .context("missing export")?;
        let mut result = [Val::I32(0)];
        function.call(&mut store, &args, &mut result)?;
        if scalar {
            return Ok(result[0]
                .i64()
                .context("expected i64")?
                .to_le_bytes()
                .to_vec());
        }
        let length = result[0].i32().context("expected i32")?;
        ensure!(
            (0..=LIMIT as i32).contains(&length),
            "invalid result length or resource error {length}"
        );
        let data = memory.unwrap().data(&store);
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
        Ok(data[output..output + length as usize].to_vec())
    }
}
