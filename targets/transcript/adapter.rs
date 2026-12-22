use crate::cases::{Adapter, Answer::*, Cases, Kind::*};
use anyhow::{Result, bail, ensure};
use components::{Digest, reference::Transcript};

pub const ADAPTER: Adapter = Adapter { reference, cases };
const SAMPLE: u64 = 0;
const SCALAR: u64 = 1;
const DIGEST: u64 = 2;

fn tag(record: &[u8]) -> u64 {
    u64::from_le_bytes(record[..8].try_into().unwrap())
}

fn reference(id: &str, args: &[Vec<u8>]) -> Result<Vec<u8>> {
    ensure!(id == "transcript.sponge" && args.len() == 1);
    let input = &args[0];
    ensure!(input.len() >= 64 && (input.len() - 64) % 40 == 0);
    let records = input[64..].chunks_exact(40);
    // Strip command framing. Transcript consumes the observed bytes in order.
    let mut proof = Vec::new();
    for record in records.clone() {
        match tag(record) {
            SAMPLE => (),
            SCALAR => proof.extend_from_slice(&record[8..32]),
            DIGEST => proof.extend_from_slice(&record[8..]),
            _ => bail!("unknown sponge command"),
        }
    }
    let mut t = Transcript::new(
        &proof,
        Digest(input[..32].try_into()?),
        Digest(input[32..64].try_into()?),
        true,
    );
    let mut output = Vec::new();
    for record in records {
        match tag(record) {
            SAMPLE => output.extend_from_slice(&t.sample().to_bytes()),
            SCALAR => {
                t.next_scalar()?;
            }
            DIGEST => {
                t.next_digest()?;
            }
            _ => unreachable!(),
        }
    }
    t.finish()?;
    Ok(output)
}

fn push(input: &mut Vec<u8>, opcode: u64, payload: &[u8]) {
    input.extend_from_slice(&opcode.to_le_bytes());
    input.extend_from_slice(payload);
    input.resize(input.len() + 32 - payload.len(), 0);
}

fn cases(id: &str, c: &mut Cases) -> Result<()> {
    ensure!(id == "transcript.sponge");
    // Same vector as Contract.v. Half two starts a new rate block.
    let seed: Vec<u8> = (0..64).collect();
    let mut crossing = seed.clone();
    for i in [64, 88, 112] {
        push(&mut crossing, SCALAR, &(i..i + 24).collect::<Vec<_>>());
    }
    push(&mut crossing, DIGEST, &(136..168).collect::<Vec<_>>());
    push(&mut crossing, SAMPLE, &[]);
    push(&mut crossing, SAMPLE, &[]);
    let expected: Vec<u8> = [
        0xd3d0_b763_db43_ac26,
        0x2c3c_e140_b5fc_0dcc,
        0x02e6_bf7c_9c8c_35da,
        0xb9bc_28fd_7a73_1f5f,
        0xd4ed_0183_97f7_49db,
        0x0ef8_a2f3_98a7_8683,
    ]
    .into_iter()
    .flat_map(u64::to_le_bytes)
    .collect();
    c.example(Positive, vec![crossing.clone()], Known(expected.clone()))?;
    let mut reversed = expected.clone();
    reversed.rotate_left(24);
    c.example(Negative, vec![crossing.clone()], Forbidden(reversed))?;
    let mut swapped = crossing.clone();
    swapped[192..224].rotate_left(16);
    c.example(Negative, vec![swapped], Forbidden(expected.clone()))?;
    let mut swapped = crossing.clone();
    swapped[..64].rotate_left(32);
    c.example(Negative, vec![swapped], Forbidden(expected.clone()))?;
    let mut ignored = crossing.clone();
    ignored[96..104].fill(255);
    ignored[232..264].fill(255);
    c.example(Boundary, vec![ignored], Known(expected))?;
    for count in 0..=9 {
        let mut input = seed.clone();
        for i in 0..count {
            push(&mut input, SCALAR, &[i; 24]);
        }
        c.example(Boundary, vec![input.clone()], Known(vec![]))?;
        for _ in 0..3 {
            push(&mut input, SAMPLE, &[]);
            c.example(Boundary, vec![input.clone()], Upstream)?;
        }
    }
    for byte in [0, 255] {
        let mut input = vec![byte; 64];
        for op in [SAMPLE, DIGEST, SCALAR, SAMPLE, SAMPLE, DIGEST, SAMPLE] {
            push(&mut input, op, &[byte; 32]);
        }
        c.example(Boundary, vec![input], Upstream)?;
    }
    c.probe(vec![crossing], 48, 448)?;
    c.abi_error("missing-seed", [[0, 0], [0, 0], [0, 0]], -2);
    c.abi_error("short-seed", [[0, 63], [64, 48], [112, 448]], -2);
    c.abi_error("partial-record", [[0, 103], [104, 0], [104, 0]], -2);
    // The error harness initializes the last 64 input bytes to 0x5a.
    c.abi_error(
        "unknown-command-before-capacity",
        [[0, 104], [104, 0], [104, 0]],
        -2,
    );
    c.abi_error("short-workspace", [[0, 64], [64, 0], [64, 447]], -1);
    c.abi_error("unaligned-empty-output", [[0, 64], [65, 0], [64, 448]], -2);
    c.abi_error("overlap-before-capacity", [[0, 64], [0, 0], [56, 8]], -2);
    c.abi_error("seed-ends-at-4g", [[4294967232, 64], [0, 0], [0, 0]], -1);
    c.seeded(|sample| {
        let count = sample.0 % 12;
        let mut input = sample.bytes(0, 64);
        for data in sample.bytes(1, count * 33).chunks_exact(33) {
            push(&mut input, u64::from(data[0] % 3), &data[1..]);
        }
        push(&mut input, SAMPLE, &[]);
        vec![input]
    })
}
