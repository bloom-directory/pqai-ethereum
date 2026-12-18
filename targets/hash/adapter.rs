use crate::cases::{Adapter, Answer::*, Cases, Kind::*};
use anyhow::{Result, ensure};
use components::reference::keccak_f;

pub const ADAPTER: Adapter = Adapter { reference, cases };
const RATE: usize = 136;
const STATE_LANES: usize = 25;
const DIGEST_BYTES: usize = 32;
const MIN_SCRATCH: usize = 400;

fn xor_block(state: &mut [u64; STATE_LANES], block: &[u8; RATE]) {
    for (lane, word) in state.iter_mut().zip(block.chunks_exact(8)) {
        *lane ^= u64::from_le_bytes(word.try_into().unwrap());
    }
}

fn keccak_hash_ref(data: &[u8]) -> Vec<u8> {
    let mut state = [0u64; STATE_LANES];
    let mut chunks = data.chunks_exact(RATE);
    for chunk in &mut chunks {
        xor_block(&mut state, chunk.try_into().unwrap());
        keccak_f(&mut state);
    }
    let tail = chunks.remainder();
    let mut block = [0u8; RATE];
    block[..tail.len()].copy_from_slice(tail);
    block[tail.len()] ^= 0x01;
    block[RATE - 1] ^= 0x80;
    xor_block(&mut state, &block);
    keccak_f(&mut state);
    state[..4]
        .iter()
        .flat_map(|lane| lane.to_le_bytes())
        .collect()
}

fn decode_hex(hex: &str) -> Vec<u8> {
    hex.as_bytes()
        .chunks_exact(2)
        .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
        .collect()
}

fn reference(operation: &str, args: &[Vec<u8>]) -> Result<Vec<u8>> {
    ensure!(operation == "hash.digest");
    ensure!(args.len() == 1);
    Ok(keccak_hash_ref(&args[0]))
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

fn cases(id: &str, c: &mut Cases) -> Result<()> {
    ensure!(id == "hash.digest");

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
