// Upstream exposes E::to_bytes and reads E only inside its private proof
// transcript, as three little-endian u64 words in c0, c1, c2 order.
use crate::cases::{Adapter, Answer::*, Cases, Kind::*};
use anyhow::{Result, ensure};
use verifier::E;

pub const ADAPTER: Adapter = Adapter { reference, cases };

fn reference(operation: &str, args: &[Vec<u8>]) -> Result<Vec<u8>> {
    ensure!(
        operation == "field-e.codec",
        "unknown E operation {operation}"
    );
    ensure!(args.len() == 1 && args[0].len() == 24);
    let limb =
        |i: usize| -> Result<u64> { Ok(u64::from_le_bytes(args[0][8 * i..8 * i + 8].try_into()?)) };
    Ok(E::new(limb(0)?, limb(1)?, limb(2)?).to_bytes().to_vec())
}

fn cases(id: &str, c: &mut Cases) -> Result<()> {
    ensure!(id == "field-e.codec");
    let ascending: Vec<u8> = (0..24).collect();
    let known =
        |c: &mut Cases, kind, bytes: Vec<u8>| c.example(kind, vec![bytes.clone()], Known(bytes));
    known(c, Positive, ascending.clone())?;
    for wrong in [
        ascending.chunks_exact(8).rev().flatten().copied().collect(),
        ascending
            .chunks_exact(8)
            .flat_map(|word| word.iter().rev().copied())
            .collect(),
        vec![0; 24],
    ] {
        c.example(Negative, vec![ascending.clone()], Forbidden(wrong))?;
    }
    for byte in [0, 255] {
        known(c, Boundary, vec![byte; 24])?;
    }
    for bit in [1u64 << 63, 1] {
        for limb in 0..3 {
            let mut bytes = vec![0; 24];
            bytes[limb * 8..limb * 8 + 8].copy_from_slice(&bit.to_le_bytes());
            known(c, Boundary, bytes)?;
        }
    }
    known(
        c,
        Positive,
        [
            0x0123456789abcdefu64,
            0x1032547698badcfe,
            0x8000000000000001,
        ]
        .into_iter()
        .flat_map(u64::to_le_bytes)
        .collect(),
    )?;
    c.abi_error("short-output", [[0, 24], [24, 23], [48, 0]], -1);
    c.abi_error("empty-output-at-input", [[0, 24], [0, 0], [8, 0]], -1);
    c.abi_error("input-ends-at-4g", [[4294967272, 24], [0, 8], [8, 0]], -1);
    c.abi_error("short-input", [[0, 23], [24, 24], [48, 0]], -2);
    c.abi_error("long-input", [[0, 25], [32, 24], [56, 0]], -2);
    c.abi_error("unaligned-input", [[1, 24], [32, 24], [56, 0]], -2);
    c.abi_error("unaligned-output", [[0, 24], [25, 24], [56, 0]], -2);
    c.abi_error("unaligned-empty-scratch", [[0, 24], [24, 24], [49, 0]], -2);
    c.abi_error("input-past-4g", [[4294967280, 24], [0, 24], [24, 0]], -2);
    c.abi_error("output-past-4g", [[0, 24], [4294967280, 24], [24, 0]], -2);
    c.abi_error("scratch-past-4g", [[0, 24], [24, 24], [4294967288, 9]], -2);
    c.abi_error("input-output-overlap", [[0, 24], [16, 24], [40, 0]], -2);
    c.abi_error("input-scratch-overlap", [[0, 24], [24, 24], [16, 8]], -2);
    c.abi_error("output-scratch-overlap", [[0, 24], [24, 32], [48, 8]], -2);
    c.abi_error(
        "overlap-before-short-output",
        [[0, 24], [16, 8], [24, 0]],
        -2,
    );
    c.seeded(|sample| vec![sample.bytes(0, 24)])
}
