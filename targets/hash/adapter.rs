use crate::cases::{Adapter, Answer::*, Cases, Kind::*};
use anyhow::{Result, bail, ensure};
use components::reference::keccak_hash;
use verifier::Digest;

pub const ADAPTER: Adapter = Adapter { reference, cases };
const DIGEST_BYTES: usize = 32;
const MIN_SCRATCH: usize = 400;

fn reference(id: &str, args: &[Vec<u8>]) -> Result<Vec<u8>> {
    match id {
        "hash.halves" => halves(args),
        "hash.digest" => {
            ensure!(args.len() == 1);
            Ok(keccak_hash(&args[0]).0.to_vec())
        }
        _ => bail!("unknown hash operation {id}"),
    }
}

fn cases(id: &str, c: &mut Cases) -> Result<()> {
    match id {
        "hash.halves" => halves_cases(c),
        "hash.digest" => digest_cases(c),
        _ => bail!("unknown hash operation {id}"),
    }
}

fn halves(args: &[Vec<u8>]) -> Result<Vec<u8>> {
    ensure!(args.len() == 1);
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

fn halves_cases(c: &mut Cases) -> Result<()> {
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

fn decode_hex(hex: &str) -> Vec<u8> {
    hex.as_bytes()
        .chunks_exact(2)
        .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
        .collect()
}

// Upstream leanVM crates/verifier/src/hash.rs VECTORS for bytes 0..n (mod 256).
const VECTORS: [(usize, &str); 11] = [
    (0, "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"),
    (1, "bc36789e7a1e281436464229828f817d6612f7b477d66591ff96a9e064bcc98a"),
    (127, "c52f0bd08793b9e8601b29753539e1bf47f8e483eed0a901e8761982449c9b4c"),
    (128, "ed4c9adc183fb8cb025b1500ec3eeae1b45517314441a187605de1bb8a64726e"),
    (135, "cbdfd9dee5faad3818d6b06f95a219fd290b0e1706f6a82e5a595b9ce9faca62"),
    (136, "7ce759f1ab7f9ce437719970c26b0a66ff11fe3e38e17df89cf5d29c7d7f807e"),
    (137, "ac73d4fae68b8453f764007c1a20ce95994187861f0c3227a3a8e99a73a3b1db"),
    (200, "bfb0aa97863e797943cf7c33bb7e880bb4543f3d2703c0923c6901c2af57b890"),
    (271, "7c974895b2a88303ff2dc6b58f438ceb0b298cac91099ac0539cc0f477506191"),
    (272, "fdf2ec49e749960d3c8521a0219af8d03e30e2b3bf19bd16150ee0eaf133d66e"),
    (512, "f55ba327291604f0e5be6651752398b7be2331aad65f5763ce067df95cc13be1"),
];

fn digest_cases(c: &mut Cases) -> Result<()> {
    for &(len, hex) in &VECTORS {
        let input: Vec<u8> = (0..len).map(|i| i as u8).collect();
        let kind = if matches!(len, 0 | 1 | 135 | 136 | 137 | 271 | 272) {
            Boundary
        } else {
            Positive
        };
        c.example(kind, vec![input], Known(decode_hex(hex)))?;
    }

    // Catch SHA3-256 (0x06 domain byte), all-zero digest, and reversed digest bytes.
    let sha3_empty = decode_hex("a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a");
    c.example(Negative, vec![vec![]], Forbidden(sha3_empty))?;
    c.example(Negative, vec![vec![]], Forbidden(vec![0; DIGEST_BYTES]))?;
    let mut rev_empty = decode_hex(VECTORS[0].1);
    rev_empty.reverse();
    c.example(Negative, vec![vec![]], Forbidden(rev_empty))?;

    let probe_input: Vec<u8> = (0..137).map(|i| i as u8).collect();
    c.probe(vec![probe_input], DIGEST_BYTES as u32, MIN_SCRATCH as u32)?;

    c.abi_error("unaligned-input", [[1, 16], [32, 32], [64, 400]], -2);
    c.abi_error("unaligned-empty-input", [[1, 0], [32, 32], [64, 400]], -2);
    c.abi_error("unaligned-output", [[0, 16], [20, 32], [64, 400]], -2);
    c.abi_error("unaligned-scratch", [[0, 16], [32, 32], [68, 400]], -2);
    c.abi_error("short-output", [[0, 16], [32, 31], [64, 400]], -1);
    c.abi_error("short-scratch", [[0, 16], [32, 32], [64, 399]], -1);
    c.abi_error("empty-output-at-input", [[0, 16], [0, 0], [64, 400]], -1);
    c.abi_error("input-ends-at-4g", [[4294967160, 136], [0, 31], [64, 400]], -1);
    c.abi_error("input-past-4g", [[4294967168, 136], [0, 32], [64, 400]], -2);
    c.abi_error("overlap-before-short-output", [[0, 32], [24, 16], [64, 400]], -2);
    c.abi_error("overlap-before-short-scratch", [[0, 32], [32, 32], [56, 399]], -2);
    c.abi_error("overlap-in-output-tail", [[0, 16], [32, 48], [72, 400]], -2);

    c.seeded(|sample| {
        let idx = sample.0 as usize;
        let len = match idx % 6 {
            0 => 0,
            1 => 135,
            2 => 136,
            3 => 137,
            4 => 272,
            _ => (idx * 37) % 600,
        };
        vec![sample.bytes(0, len)]
    })
}
