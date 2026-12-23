use crate::abi::{Effects, Probe};
use crate::{Options, wasm::Candidate};
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{collections::BTreeSet, fs};

pub type Inputs = Vec<Vec<u8>>;
type Reference = fn(&str, &[Vec<u8>]) -> Result<Vec<u8>>;
pub struct Adapter {
    pub reference: Reference,
    pub cases: fn(&str, &mut Cases) -> Result<()>,
}

#[derive(Deserialize)]
struct Manifest {
    schema: u32,
    milestones: Vec<Milestone>,
}

#[derive(Deserialize)]
struct Milestone {
    id: String,
    export: Export,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Export {
    name: String,
    abi: String,
    inputs: usize,
    memory: Option<Effects>,
}

#[derive(Serialize)]
struct AbiError {
    name: String,
    regions: Vec<[u32; 2]>,
    expected: i32,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Positive,
    Boundary,
    Negative,
    Generated,
}

pub enum Answer {
    Upstream,
    Known(Vec<u8>),
    Forbidden(Vec<u8>),
}

pub struct Sample(pub usize);
impl Sample {
    pub fn bytes(&self, stream: usize, len: usize) -> Vec<u8> {
        let mut buf = vec![0; len];
        for (block, part) in buf.chunks_mut(32).enumerate() {
            let hash = Sha256::digest(format!("1:{}:{stream}:{block}", self.0));
            part.copy_from_slice(&hash[..part.len()]);
        }
        buf
    }
}

type Check<'a> = dyn FnMut(Inputs, Answer) -> Result<()> + 'a;
pub struct Cases<'a> {
    check: &'a mut Check<'a>,
    failed: bool,
    budget: usize,
    seen: BTreeSet<Kind>,
    errors: Vec<AbiError>,
    probe: Option<Probe>,
}

impl Cases<'_> {
    pub fn example(&mut self, kind: Kind, inputs: Inputs, answer: Answer) -> Result<()> {
        ensure!(
            !matches!(answer, Answer::Forbidden(_)) || kind == Kind::Negative,
            "only negative examples can forbid an answer"
        );
        // An adapter cannot discard a failed comparison and continue to a pass.
        ensure!(!self.failed, "previous comparison failed");
        self.failed = true;
        (self.check)(inputs, answer)?;
        self.failed = false;
        self.seen.insert(kind);
        Ok(())
    }

    pub fn seeded(&mut self, generate: impl Fn(Sample) -> Inputs) -> Result<()> {
        for i in 0..self.budget {
            self.example(Kind::Generated, generate(Sample(i)), Answer::Upstream)?;
        }
        Ok(())
    }

    pub fn probe(&mut self, inputs: Inputs, output: u32, scratch: u32) -> Result<()> {
        ensure!(self.probe.is_none(), "duplicate buffer probe");
        self.probe = Some(Probe {
            inputs,
            output,
            scratch,
        });
        Ok(())
    }

    pub fn abi_error(&mut self, name: &str, regions: impl Into<Vec<[u32; 2]>>, expected: i32) {
        self.errors.push(AbiError {
            name: name.into(),
            regions: regions.into(),
            expected,
        });
    }

    fn validate(&self, export: &Export) -> Result<()> {
        ensure!(!self.failed, "adapter discarded a failed comparison");
        ensure!(
            [Kind::Positive, Kind::Boundary, Kind::Negative]
                .iter()
                .all(|kind| self.seen.contains(kind)),
            "need positive, boundary and negative examples"
        );
        let buffers = export.abi == "buffers";
        ensure!(
            buffers == export.memory.is_some(),
            "only buffers require memory effects"
        );
        ensure!(
            buffers == self.probe.is_some(),
            "only buffers require a valid layout probe"
        );
        let mut names = BTreeSet::new();
        for case in &self.errors {
            ensure!(export.abi == "buffers", "ABI errors require buffers");
            ensure!(
                !case.name.trim().is_empty() && names.insert(&case.name),
                "missing or duplicate ABI error name"
            );
            ensure!(
                case.regions.len() == export.inputs + 2,
                "{}: expected input, output and scratch regions",
                case.name
            );
            ensure!(
                matches!(case.expected, -1 | -2),
                "{}: invalid ABI status",
                case.name
            );
        }
        Ok(())
    }
}

#[derive(Default)]
struct FuelStats {
    count: u64,
    total: u128,
    min: u64,
    max: u64,
}

impl FuelStats {
    fn record(&mut self, used: u64) {
        if self.count == 0 || used < self.min {
            self.min = used;
        }
        self.max = self.max.max(used);
        self.total += u128::from(used);
        self.count += 1;
    }

    fn summary(&self) -> Option<String> {
        match self.count {
            0 => None,
            _ if self.min == self.max => Some(format!("{} fuel/call", self.min)),
            _ => Some(format!(
                "{:.2} fuel/call (min {}, max {})",
                self.total as f64 / self.count as f64,
                self.min,
                self.max
            )),
        }
    }
}

pub fn compare(
    opts: &Options,
    label: &str,
    candidate: &Candidate,
    export: &str,
    input: &Inputs,
    expected: &[u8],
    effects: Option<Effects>,
) -> Result<u64> {
    let actual = candidate.call(
        export,
        input,
        effects.map(|policy| (policy, expected.len())),
    );
    if let Ok((bytes, used)) = &actual
        && bytes == expected
    {
        return Ok(*used);
    }
    let actual = actual.map(|(bytes, _)| bytes);
    let report = serde_json::json!({"case":label,"upstream":opts.pin,"sha256":candidate.hashes,
        "export":export,"input":input,"expected":expected,"actual":actual.as_ref().ok(),
        "error":actual.as_ref().err().map(|e|format!("{e:#}"))});
    save_failure(&report)?;
    bail!("{label}: Wasm differs from upstream, see tests/target/failures/counterexample.json")
}

fn save_failure(report: &serde_json::Value) -> Result<()> {
    let path = std::path::Path::new("tests/target/failures");
    fs::create_dir_all(path)?;
    fs::write(
        path.join("counterexample.json"),
        serde_json::to_vec(report)?,
    )?;
    Ok(())
}

pub fn run(
    opts: &Options,
    name: &str,
    candidate: Option<&Candidate>,
    adapter: Adapter,
) -> Result<()> {
    let manifest: Manifest =
        toml::from_str(&fs::read_to_string(format!("targets/{name}/target.toml"))?)?;
    ensure!(
        manifest.schema == 1 && !manifest.milestones.is_empty(),
        "invalid target manifest"
    );
    let names: BTreeSet<_> = manifest
        .milestones
        .iter()
        .map(|m| m.export.name.as_str())
        .collect();
    ensure!(
        names.len() == manifest.milestones.len(),
        "duplicate export in {name}"
    );
    if let Some(c) = candidate {
        c.validate_exports(
            &names,
            manifest.milestones.iter().all(|m| m.export.abi == "i64"),
        )?;
    }
    let mut selected = false;
    for Milestone { id, export } in manifest.milestones {
        if opts.selection.contains('.') && id != opts.selection {
            continue;
        }
        selected = true;
        let scalar = export.abi == "i64";
        ensure!(scalar || export.abi == "buffers", "unknown ABI {id}");
        ensure!(
            scalar == export.memory.is_none(),
            "{id}: memory effects required only for buffer calls"
        );
        let wasm = candidate.filter(|c| c.has(&export.name));
        if opts.selection == id && candidate.is_some() || opts.proved(&id) {
            ensure!(wasm.is_some(), "missing export for {id}");
        }
        let mut count = 0;
        let mut fuel = FuelStats::default();
        let mut check = |inputs: Inputs, expected: Answer| -> Result<()> {
            ensure!(inputs.len() == export.inputs, "{id}: wrong input count");
            let answer = (adapter.reference)(&id, &inputs)?;
            if scalar {
                ensure!(
                    inputs.iter().all(|buf| buf.len() == 8) && answer.len() == 8,
                    "{id}: expected i64 words"
                );
            }
            match expected {
                Answer::Known(value) => {
                    ensure!(answer == value, "{id}: upstream known answer mismatch")
                }
                Answer::Forbidden(value) => {
                    ensure!(answer != value, "{id}: forbidden reference result")
                }
                Answer::Upstream => (),
            }
            if let Some(c) = wasm {
                let used = compare(
                    opts,
                    &format!("{id} seed 1 case {count}"),
                    c,
                    &export.name,
                    &inputs,
                    &answer,
                    export.memory,
                )?;
                if opts.fuel {
                    fuel.record(used);
                }
            }
            count += 1;
            Ok(())
        };
        let mut cases = Cases {
            check: &mut check,
            failed: false,
            budget: if opts.extended {
                100_000
            } else if opts.ci {
                10_000
            } else {
                128
            },
            seen: BTreeSet::new(),
            errors: vec![],
            probe: None,
        };
        (adapter.cases)(&id, &mut cases).with_context(|| format!("cases for {id}"))?;
        cases.validate(&export)?;
        if let Some(probe) = &cases.probe {
            ensure!(
                probe.inputs.len() == export.inputs,
                "{id}: wrong probe arity"
            );
            let answer = (adapter.reference)(&id, &probe.inputs)?;
            let layouts = probe.layouts(answer.len())?;
            if let Some(c) = wasm {
                for layout in &layouts {
                    if let Err(error) = c.check_layout(
                        &export.name,
                        &layout.regions,
                        layout.expected,
                        &probe.inputs,
                        &answer,
                        export.memory,
                    ) {
                        save_failure(
                            &serde_json::json!({"case":id,"upstream":opts.pin,"sha256":c.hashes,"export":export.name,"layout":layout,"input":probe.inputs,"answer":answer,"error":format!("{error:#}")}),
                        )?;
                        return Err(error)
                            .with_context(|| format!("{id}: ABI layout {}", layout.name));
                    }
                }
            }
            println!(
                "{id}: {} ABI layouts, {}",
                layouts.len(),
                if wasm.is_some() {
                    "Wasm"
                } else {
                    "pending (no Wasm export)"
                }
            );
        }
        if !cases.errors.is_empty() {
            if let Some(c) = wasm {
                for case in &cases.errors {
                    if let Err(error) = c.check_error(&export.name, &case.regions, case.expected) {
                        save_failure(&serde_json::json!({"case":id,"upstream":opts.pin,
                            "sha256":c.hashes,"export":export.name,"abi_error":case,
                            "error":format!("{error:#}")}))?;
                        return Err(error)
                            .with_context(|| format!("{id}: ABI error fixture {}", case.name));
                    }
                }
                println!("{id}: {} ABI error cases, Wasm", cases.errors.len());
            } else {
                println!(
                    "{id}: {} ABI error cases pending (no Wasm export)",
                    cases.errors.len()
                );
            }
        }
        println!(
            "{id}: {count} cases, Rust {}",
            if wasm.is_some() {
                "+ Wasm"
            } else {
                "reference only"
            }
        );
        if let Some(summary) = fuel.summary() {
            println!("{id}: {summary}");
        }
    }
    ensure!(selected, "unregistered milestone {}", opts.selection);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fuel_per_call() {
        let mut fuel = FuelStats::default();
        assert_eq!(fuel.summary(), None);
        fuel.record(10);
        fuel.record(10);
        assert_eq!(fuel.summary().as_deref(), Some("10 fuel/call"));
        fuel.record(3);
        assert_eq!(
            fuel.summary().as_deref(),
            Some("7.67 fuel/call (min 3, max 10)")
        );
    }

    #[test]
    fn coverage_and_abi_errors() -> Result<()> {
        let mut cases = Cases {
            check: &mut |_, _| Ok(()),
            failed: false,
            budget: 2,
            seen: BTreeSet::new(),
            errors: vec![],
            probe: None,
        };
        let mut export = Export {
            name: "probe".into(),
            abi: "buffers".into(),
            inputs: 1,
            memory: Some(toml::from_str(
                "output=\"capacity\"\nscratch=\"writable\"\non_error=\"preserve\"",
            )?),
        };
        cases.probe(vec![vec![0]], 1, 0)?;
        for kind in [Kind::Positive, Kind::Boundary, Kind::Negative] {
            assert!(cases.validate(&export).is_err());
            cases.example(kind, vec![vec![]], Answer::Upstream)?;
        }
        cases.validate(&export)?;
        for (name, regions, status) in [("", 3, -1), ("bad", 2, -1), ("bad", 3, -3)] {
            cases.abi_error(name, vec![[0, 0]; regions], status);
            assert!(cases.validate(&export).is_err());
            cases.errors.clear();
        }
        cases.abi_error("bad", [[0, 0]; 3], -2);
        cases.validate(&export)?;
        export.abi = "i64".into();
        assert!(cases.validate(&export).is_err());
        export.abi = "buffers".into();
        cases.abi_error("bad", [[0, 0]; 3], -1);
        assert!(cases.validate(&export).is_err());
        Ok(())
    }

    #[test]
    fn variable_shapes_and_propagation() -> Result<()> {
        let mut lengths = vec![];
        let mut record = |inputs: Inputs, _| {
            lengths.push(inputs[0].len());
            Ok(())
        };
        let mut cases = Cases {
            check: &mut record,
            failed: false,
            budget: 3,
            seen: BTreeSet::new(),
            errors: vec![],
            probe: None,
        };
        cases.seeded(|s| vec![s.bytes(0, s.0 * 19)])?;
        assert_eq!(lengths, [0, 19, 38]);
        let mut bad = Cases {
            check: &mut |_, _| bail!("failed comparison"),
            failed: false,
            budget: 1,
            seen: BTreeSet::new(),
            errors: vec![],
            probe: None,
        };
        assert!(
            bad.example(Kind::Positive, vec![], Answer::Upstream)
                .is_err()
        );
        assert!(bad.failed);
        Ok(())
    }
}
