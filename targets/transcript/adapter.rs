use crate::cases::{Adapter, Answer::*, Cases, Kind::*};
use anyhow::{Result, bail, ensure};
use components::{Digest, VerifierError, reference::Transcript};
use std::borrow::Cow;

pub const ADAPTER: Adapter = Adapter { reference, cases };
const SCALAR: u32 = u32::MAX;
const ZERO: Digest = Digest([0; 32]);

// A height-zero opening invokes the private back() exactly once. Pad both
// the input and the request equally so even a short read stays short.
fn suffix(proof: &[u8], n: usize) -> Result<Option<Vec<u8>>> {
    let pad = (8 - n % 8) % 8;
    let mut buffer = Cow::Borrowed(proof);
    if pad != 0 {
        buffer.to_mut().extend_from_slice(&[0; 7][..pad]);
    }
    let words = (n + pad) / 8;
    // There is no root to authenticate in a cursor request.
    let mut reader = Transcript::new(&buffer, ZERO, ZERO, false);
    match reader.merkle(ZERO, 0, &[0], words, words) {
        Ok(rows) => {
            let bytes: Vec<_> = rows[0].iter().flat_map(|w| w.to_bytes()).take(n).collect();
            ensure!(bytes.len() == n && proof.ends_with(&bytes));
            Ok(Some(bytes))
        }
        Err(VerifierError::ProofExhausted) => Ok(None),
        Err(e) => bail!("unexpected suffix error: {e:?}"),
    }
}

fn reference(id: &str, args: &[Vec<u8>]) -> Result<Vec<u8>> {
    ensure!(id == "transcript.cursor" && args.len() == 2 && args[1].len() % 4 == 0);
    let commands = args[1]
        .chunks_exact(4)
        .map(|b| u32::from_le_bytes(b.try_into().unwrap()));
    // Reserve suffixes first. The two ends commute until exhaustion, which
    // discards the entire trace regardless of which request crossed first.
    let mut prefix = args[0].as_slice();
    let mut payloads = Vec::new();
    let mut count = 0;
    for command in commands.clone() {
        if command == SCALAR {
            count += 1;
        } else {
            let Some(bytes) = suffix(prefix, command as usize)? else {
                return Ok(vec![1]);
            };
            prefix = &prefix[..prefix.len() - bytes.len()];
            payloads.push(bytes);
        }
    }
    let mut reader = Transcript::new(prefix, ZERO, ZERO, true);
    for _ in 0..count {
        match reader.next_scalar() {
            Ok(_) => (),
            Err(VerifierError::ProofExhausted) => return Ok(vec![1]),
            Err(e) => bail!("unexpected scalar error: {e:?}"),
        }
    }
    ensure!(reader.scalars_read() == count);
    let read = match reader.finish() {
        Ok(read) => read,
        Err(VerifierError::ProofNotConsumed) => return Ok(vec![2]),
        Err(e) => bail!("unexpected finish error: {e:?}"),
    };
    let mut scalars = read.scalars.into_iter();
    let mut payloads = payloads.into_iter();
    let mut result = vec![0];
    for command in commands {
        if command == SCALAR {
            result.extend(scalars.next().unwrap().to_bytes());
        } else {
            result.extend(payloads.next().unwrap());
        }
    }
    Ok(result)
}

fn inputs(proof: Vec<u8>, plan: &[u32]) -> Vec<Vec<u8>> {
    vec![proof, plan.iter().flat_map(|n| n.to_le_bytes()).collect()]
}

fn cases(id: &str, c: &mut Cases) -> Result<()> {
    ensure!(id == "transcript.cursor");
    let mixed = inputs((0..64).collect(), &[8, SCALAR, 8, SCALAR]);
    let answer = [0]
        .into_iter()
        .chain(56..64)
        .chain(0..24)
        .chain(48..56)
        .chain(24..48)
        .collect();
    c.example(Positive, mixed.clone(), Known(answer))?;
    c.probe(mixed, 65, 0)?;
    for plan in [&[][..], &[0, 0]] {
        c.example(Boundary, inputs(vec![], plan), Known(vec![0]))?;
        c.example(Negative, inputs(vec![1], plan), Known(vec![2]))?;
    }
    for n in 0..24 {
        c.example(Negative, inputs(vec![255; n], &[SCALAR]), Known(vec![1]))?;
    }
    for plan in [[SCALAR, 1], [1, SCALAR], [12, 13], [0, SCALAR - 1]] {
        c.example(Negative, inputs(vec![1; 24], &plan), Known(vec![1]))?;
    }
    c.example(Negative, inputs(vec![1; 26], &[SCALAR, 1]), Known(vec![2]))?;
    c.example(
        Boundary,
        inputs(vec![255; 24], &[SCALAR]),
        Known([vec![0], vec![255; 24]].concat()),
    )?;
    for n in 0..=33u8 {
        let expected = [0].into_iter().chain(25..25 + n).chain(0..25).collect();
        c.example(
            Generated,
            inputs((0..25 + n).collect(), &[n.into(), SCALAR, 1]),
            Known(expected),
        )?;
    }
    c.abi_error("partial-command", [[0, 24], [24, 5], [32, 32], [64, 0]], -2);
    c.abi_error(
        "partial-before-capacity",
        [[0, 0], [0, 2], [0, 0], [0, 0]],
        -2,
    );
    c.abi_error(
        "missing-command-byte",
        [[0, 8], [8, 3], [16, 8], [24, 0]],
        -2,
    );
    c.abi_error(
        "unaligned-empty-plan",
        [[0, 8], [9, 0], [16, 8], [24, 0]],
        -2,
    );
    c.abi_error(
        "overlap-before-capacity",
        [[0, 24], [16, 4], [32, 0], [32, 0]],
        -2,
    );
    c.abi_error("empty-output", [[0, 0]; 4], -1);
    c.abi_error(
        "trailing-at-4g",
        [[4294967288, 8], [0, 0], [0, 0], [0, 0]],
        -1,
    );
    c.seeded(|sample| {
        let b = sample.bytes(0, 3);
        let x = u32::from(b[0] % 65);
        let y = u32::from(b[1] % 65);
        let mut plan = [SCALAR, x, SCALAR, y, 0];
        plan.rotate_left(usize::from(b[2] % 5));
        let len = (48 + x + y) as usize;
        let size = match sample.0 % 4 {
            0 => len - 1,
            1 => len + 1,
            _ => len,
        };
        inputs(sample.bytes(1, size), &plan)
    })
}
