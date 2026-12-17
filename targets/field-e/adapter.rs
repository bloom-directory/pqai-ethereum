// Upstream exposes E::to_bytes and reads E only inside its private proof
// transcript, as three little-endian u64 words in c0, c1, c2 order.
use crate::cases::{Adapter, Answer::*, Cases, Kind::*};
use anyhow::{Result, bail, ensure};
use verifier::E;

pub const ADAPTER: Adapter = Adapter { reference, cases };

fn cases(id: &str, c: &mut Cases) -> Result<()> {
    if id == "field-e.add" {
        return add_cases(c);
    }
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
    c.probe(vec![ascending], 24, 0)?;
    // Length rules, empty regions and error precedence belong to this codec.
    c.abi_error("empty-output-at-input", [[0, 24], [0, 0], [8, 0]], -1);
    c.abi_error("input-ends-at-4g", [[4294967272, 24], [0, 8], [8, 0]], -1);
    c.abi_error("short-input", [[0, 23], [24, 24], [48, 0]], -2);
    c.abi_error("long-input", [[0, 25], [32, 24], [56, 0]], -2);
    c.abi_error("unaligned-empty-scratch", [[0, 24], [24, 24], [49, 0]], -2);
    c.abi_error(
        "overlap-before-short-output",
        [[0, 24], [16, 8], [24, 0]],
        -2,
    );
    c.seeded(|sample| vec![sample.bytes(0, 24)])
}

fn decode(bytes: &[u8]) -> Result<E> {
    ensure!(bytes.len() == 24);
    let limb =
        |i: usize| -> Result<u64> { Ok(u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into()?)) };
    Ok(E::new(limb(0)?, limb(1)?, limb(2)?))
}

fn reference(operation: &str, args: &[Vec<u8>]) -> Result<Vec<u8>> {
    match (operation, args) {
        ("field-e.codec", [x]) => Ok(decode(x)?.to_bytes().to_vec()),
        ("field-e.add", [x, y]) => {
            let sum = (decode(x)? + decode(y)?).to_bytes();
            ensure!(
                sum.iter()
                    .zip(x.iter().zip(y))
                    .all(|(&z, (&a, &b))| z == a ^ b),
                "E addition disagrees with bytewise XOR"
            );
            Ok(sum.to_vec())
        }
        _ => bail!("invalid E operation or arity for {operation}"),
    }
}

fn add_cases(c: &mut Cases) -> Result<()> {
    let a: Vec<u8> = (0..24).collect();
    let b: Vec<u8> = [0xffu8, 0x55, 0x80]
        .into_iter()
        .flat_map(|x| [x; 8])
        .collect();
    let probe = vec![a.clone(), b.clone()];
    c.example(
        Positive,
        probe.clone(),
        Known(vec![
            255, 254, 253, 252, 251, 250, 249, 248, 93, 92, 95, 94, 89, 88, 91, 90, 144, 145, 146,
            147, 148, 149, 150, 151,
        ]),
    )?;
    for x in [a.clone(), vec![0; 24], vec![255; 24]] {
        c.example(Boundary, vec![x.clone(), x.clone()], Known(vec![0; 24]))?;
        c.example(Boundary, vec![vec![0; 24], x.clone()], Known(x.clone()))?;
        c.example(Boundary, vec![x.clone(), vec![0; 24]], Known(x))?;
    }
    // A one-bit difference must survive only at the corresponding position.
    for bit in 0..192 {
        let mut delta = vec![0; 24];
        delta[bit / 8] = 1 << (bit % 8);
        let mut changed = a.clone();
        changed[bit / 8] ^= delta[bit / 8];
        c.example(Boundary, vec![a.clone(), changed], Known(delta))?;
    }
    for wrong in [a.clone(), b, vec![0; 24]] {
        c.example(Negative, probe.clone(), Forbidden(wrong))?;
    }
    // Integer addition would propagate a carry instead of cancelling 1 + 1.
    c.example(
        Negative,
        vec![vec![1; 24], vec![1; 24]],
        Forbidden(vec![2; 24]),
    )?;
    c.probe(probe, 24, 0)?;
    c.abi_error("short-left", [[0, 23], [24, 24], [48, 24], [72, 0]], -2);
    c.abi_error("long-left", [[0, 25], [32, 24], [56, 24], [80, 0]], -2);
    c.abi_error("short-right", [[0, 24], [24, 23], [48, 24], [72, 0]], -2);
    c.abi_error("long-right", [[0, 24], [24, 25], [56, 24], [80, 0]], -2);
    c.abi_error(
        "same-input-address",
        [[0, 24], [0, 24], [48, 24], [72, 0]],
        -2,
    );
    c.abi_error(
        "overlap-before-short-output",
        [[0, 24], [24, 24], [40, 8], [48, 0]],
        -2,
    );
    c.abi_error(
        "unaligned-empty-scratch",
        [[0, 24], [24, 24], [48, 24], [73, 0]],
        -2,
    );
    c.abi_error(
        "empty-output-at-input",
        [[0, 24], [24, 24], [24, 0], [0, 0]],
        -1,
    );
    c.abi_error(
        "right-ends-at-4g",
        [[0, 24], [4294967272, 24], [24, 23], [48, 0]],
        -1,
    );
    c.seeded(|sample| vec![sample.bytes(0, 24), sample.bytes(1, 24)])
}
