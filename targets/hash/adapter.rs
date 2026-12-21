use crate::cases::{Adapter, Answer::*, Cases, Kind::*};
use anyhow::{Result, ensure};
use verifier::Digest;

pub const ADAPTER: Adapter = Adapter { reference, cases };

fn reference(id: &str, args: &[Vec<u8>]) -> Result<Vec<u8>> {
    ensure!(id == "hash.halves" && args.len() == 1);
    let digest = Digest(args[0].as_slice().try_into()?);
    let words = digest.words();
    for (word, bytes) in words.iter().zip(digest.0.chunks_exact(8)) {
        ensure!(word.to_le_bytes() == bytes, "digest word order mismatch");
    }
    let (left, right) = digest.halves();
    let mut output = Vec::with_capacity(48);
    for (half, bytes) in [left, right].into_iter().zip(digest.0.chunks_exact(16)) {
        let encoded = half.to_bytes();
        ensure!(
            &encoded[..16] == bytes && encoded[16..] == [0; 8],
            "digest half did not round-trip with a zero top limb"
        );
        output.extend_from_slice(&encoded);
    }
    Ok(output)
}

fn cases(id: &str, c: &mut Cases) -> Result<()> {
    ensure!(id == "hash.halves");
    let digest: Vec<u8> = (0..32).collect();
    let expected: Vec<u8> = (0..16).chain([0; 8]).chain(16..32).chain([0; 8]).collect();
    c.example(Positive, vec![digest.clone()], Known(expected.clone()))?;
    let mut swapped_halves = expected.clone();
    swapped_halves.rotate_left(24);
    let mut swapped_words = expected.clone();
    for half in swapped_words.chunks_exact_mut(24) {
        half[..16].rotate_left(8);
    }
    let mut reversed_bytes = expected.clone();
    for word in reversed_bytes.chunks_exact_mut(8) {
        word.reverse();
    }
    for wrong in [swapped_halves, swapped_words, reversed_bytes] {
        c.example(Negative, vec![digest.clone()], Forbidden(wrong))?;
    }
    for i in [16, 40] {
        let mut wrong = expected.clone();
        wrong[i] = 1;
        c.example(Negative, vec![digest.clone()], Forbidden(wrong))?;
    }
    for byte in [0, 255] {
        let half = [[byte; 16].as_slice(), &[0; 8]].concat();
        c.example(Boundary, vec![vec![byte; 32]], Known(half.repeat(2)))?;
    }
    let mut high_bits = vec![0; 32];
    high_bits[15] = 0x80;
    high_bits[31] = 0x80;
    let mut high_result = vec![0; 48];
    high_result[15] = 0x80;
    high_result[39] = 0x80;
    c.example(Boundary, vec![high_bits], Known(high_result))?;
    for bit in 0..256 {
        let mut input = vec![0; 32];
        let mut output = vec![0; 48];
        input[bit / 8] = 1 << (bit % 8);
        output[bit / 8 + 8 * (bit / 128)] = input[bit / 8];
        c.example(Generated, vec![input], Known(output))?;
    }
    c.probe(vec![digest], 48, 0)?;
    c.abi_error("short-digest", [[0, 31], [32, 48], [80, 0]], -2);
    c.abi_error("long-digest", [[0, 33], [40, 48], [88, 0]], -2);
    c.abi_error("wrong-length-before-capacity", [[0, 0], [0, 0], [0, 0]], -2);
    c.abi_error("unaligned-empty-scratch", [[0, 32], [32, 48], [81, 0]], -2);
    c.abi_error("overlap-before-capacity", [[0, 32], [24, 8], [32, 0]], -2);
    c.abi_error("empty-output-at-input", [[0, 32], [0, 0], [0, 0]], -1);
    c.abi_error(
        "digest-ends-at-4g",
        [[4294967264, 32], [0, 47], [48, 0]],
        -1,
    );
    c.seeded(|sample| vec![sample.bytes(0, 32)])
}
