use crate::{Options, wasm::Candidate};
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
};

pub type Inputs = Vec<Vec<u8>>;

type Reference = fn(&str, &[Vec<u8>]) -> Result<Vec<u8>>;
pub struct Adapter {
    pub reference: Reference,
    pub vectors: fn(&str) -> Result<Vec<Example>>,
}

#[derive(Deserialize)]
pub struct Example {
    pub input: Vec<String>,
    pub expected: Option<String>,
    pub forbidden: Option<String>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct AbiError {
    name: String,
    regions: Vec<[u32; 2]>,
    expected: i32,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Plan {
    reference: String,
    export: String,
    abi: String,
    generators: Vec<String>,
    seed: u64,
    samples: usize,
    #[serde(default)]
    corners: Vec<String>,
    examples: Vec<Example>,
    #[serde(default)]
    abi_errors: Vec<AbiError>,
}

impl Plan {
    pub fn validate_errors(&self, arity: usize) -> Result<()> {
        let mut names = BTreeSet::new();
        for case in &self.abi_errors {
            ensure!(self.abi == "buffers", "ABI error fixtures require buffers");
            ensure!(
                !case.name.trim().is_empty() && names.insert(&case.name),
                "missing or duplicate ABI error name"
            );
            ensure!(
                case.regions.len() == arity + 2,
                "{}: expected input, output and scratch regions",
                case.name
            );
            ensure!(
                matches!(case.expected, -1 | -2),
                "{}: invalid error status",
                case.name
            );
        }
        Ok(())
    }
}

fn decode(text: &str, scalar: bool) -> Result<Vec<u8>> {
    ensure!(
        text.is_ascii() && text.len().is_multiple_of(2),
        "expected hexadecimal input"
    );
    if scalar {
        ensure!(text.len() == 16, "expected 16 hex digits");
        return Ok(u64::from_str_radix(text, 16)?.to_le_bytes().to_vec());
    }
    (0..text.len())
        .step_by(2)
        .map(|i| Ok(u8::from_str_radix(&text[i..i + 2], 16)?))
        .collect()
}

pub fn compare(
    opts: &Options,
    label: &str,
    candidate: &Candidate,
    export: &str,
    input: &Inputs,
    expected: &[u8],
    scalar: bool,
) -> Result<()> {
    let actual = candidate.call(export, input, scalar);
    if actual.as_deref().ok() == Some(expected) {
        return Ok(());
    }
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
    let plans: BTreeMap<String, Plan> =
        serde_json::from_slice(&fs::read(format!("targets/{name}/fixtures.json"))?)?;
    let names: BTreeSet<_> = plans.values().map(|p| p.export.as_str()).collect();
    ensure!(names.len() == plans.len(), "duplicate export in {name}");
    if let Some(c) = candidate {
        c.validate_exports(&names, plans.values().all(|p| p.abi == "i64"))?;
    }
    for (id, p) in plans {
        if opts.selection.contains('.') && id != opts.selection {
            continue;
        }
        let scalar = p.abi == "i64";
        ensure!(scalar || p.abi == "buffers", "unknown ABI {}", p.abi);
        let wasm = candidate.filter(|c| c.has(&p.export));
        if opts.selection == id && candidate.is_some() || opts.proved(&id) {
            ensure!(wasm.is_some(), "missing export for {id}");
        }
        let mut count = 0;
        let mut check =
            |input: Inputs, expected: Option<&str>, forbidden: Option<&str>| -> Result<()> {
                let answer = (adapter.reference)(&p.reference, &input)?;
                if let Some(e) = expected {
                    ensure!(
                        answer == decode(e, scalar)?,
                        "{id}: upstream known answer mismatch"
                    )
                }
                if let Some(f) = forbidden {
                    ensure!(
                        answer != decode(f, scalar)?,
                        "{id}: forbidden reference result"
                    )
                }
                if let Some(c) = wasm {
                    compare(
                        opts,
                        &format!("{id} seed {} case {count}", p.seed),
                        c,
                        &p.export,
                        &input,
                        &answer,
                        scalar,
                    )?;
                }
                count += 1;
                Ok(())
            };
        let example =
            |e: &Example| -> Result<Inputs> { e.input.iter().map(|x| decode(x, scalar)).collect() };
        for row in &p.examples {
            check(
                example(row)?,
                row.expected.as_deref(),
                row.forbidden.as_deref(),
            )?;
        }
        let arity = p
            .examples
            .first()
            .context("missing fixture examples")?
            .input
            .len();
        p.validate_errors(arity)?;
        for generator in &p.generators {
            match generator.as_str() {
                "upstream" => {
                    let rows = (adapter.vectors)(&p.reference)?;
                    ensure!(!rows.is_empty(), "empty upstream suite {id}");
                    for e in rows {
                        check(example(&e)?, e.expected.as_deref(), e.forbidden.as_deref())?;
                    }
                }
                "basis-pairs" | "corners" if scalar && arity == 2 => {
                    let words: Vec<u64> = if generator == "basis-pairs" {
                        (0..64).map(|i| 1 << i).collect()
                    } else {
                        ensure!(!p.corners.is_empty(), "{id}: missing corner values");
                        p.corners
                            .iter()
                            .map(|s| u64::from_str_radix(s, 16))
                            .collect::<Result<_, _>>()?
                    };
                    for a in &words {
                        for b in &words {
                            check(
                                vec![a.to_le_bytes().to_vec(), b.to_le_bytes().to_vec()],
                                None,
                                None,
                            )?;
                        }
                    }
                }
                "seeded" => {
                    let n = if opts.extended {
                        p.samples * 10
                    } else if opts.ci {
                        p.samples
                    } else {
                        p.samples.min(128)
                    };
                    let shape = example(&p.examples[0])?;
                    for i in 0..n {
                        let mut inputs = shape.clone();
                        for (j, buf) in inputs.iter_mut().enumerate() {
                            for (k, part) in buf.chunks_mut(32).enumerate() {
                                let hash = Sha256::digest(format!("{}:{i}:{j}:{k}", p.seed));
                                part.copy_from_slice(&hash[..part.len()]);
                            }
                        }
                        check(inputs, None, None)?;
                    }
                }
                _ => bail!("unsupported generator {generator} for {id}"),
            }
        }
        ensure!(count > 0);
        if !p.abi_errors.is_empty() {
            if let Some(c) = wasm {
                for case in &p.abi_errors {
                    if let Err(error) = c.check_error(&p.export, &case.regions, case.expected) {
                        save_failure(&serde_json::json!({"case":id,"upstream":opts.pin,
                            "sha256":c.hashes,"export":p.export,"abi_error":case,
                            "error":format!("{error:#}")}))?;
                        return Err(error)
                            .with_context(|| format!("{id}: ABI error fixture {}", case.name));
                    }
                }
                println!("{id}: {} ABI error cases, Wasm", p.abi_errors.len());
            } else {
                println!(
                    "{id}: {} ABI error cases pending (no Wasm export)",
                    p.abi_errors.len()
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
    }
    Ok(())
}
