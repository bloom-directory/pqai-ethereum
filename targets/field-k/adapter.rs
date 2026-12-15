// Bind the public operations directly. The independent known answers are
// read from the same pinned source as the compiled verifier crate.
use crate::cases::{Adapter, Example};
use anyhow::{Result, bail, ensure};
use verifier::K;

pub const ADAPTER: Adapter = Adapter { reference, vectors };

fn reference(operation: &str, args: &[Vec<u8>]) -> Result<Vec<u8>> {
    ensure!(args.len() == 2);
    let x = K(u64::from_le_bytes(args[0].as_slice().try_into()?));
    let y = K(u64::from_le_bytes(args[1].as_slice().try_into()?));
    let result = match operation {
        "K::add" => x + y,
        "K::mul" => x * y,
        _ => bail!("unknown K operation {operation}"),
    };
    Ok(result.to_bytes().to_vec())
}

fn vectors(operation: &str) -> Result<Vec<Example>> {
    ensure!(operation == "K::mul");
    let source = include_str!("../../tests/target/leanVM/crates/verifier/src/field.rs");
    let mut rows = vec![];
    for line in source
        .split_once("const K_VECTORS:")
        .unwrap()
        .1
        .lines()
        .skip(1)
    {
        let line = line.trim();
        if line == "];" {
            break;
        }
        let fields: Vec<_> = line
            .trim_start_matches('(')
            .trim_end_matches("),")
            .split(", ")
            .map(|v| v.trim_start_matches("0x").to_owned())
            .collect();
        ensure!(fields.len() == 3, "review upstream K_VECTORS format");
        rows.push(Example {
            input: fields[..2].to_vec(),
            expected: Some(fields[2].clone()),
            forbidden: None,
        });
    }
    ensure!(rows.len() == 3, "review upstream K_VECTORS coverage");
    Ok(rows)
}
