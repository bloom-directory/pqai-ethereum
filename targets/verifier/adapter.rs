use crate::cases::{Adapter, Answer::*, Cases, Kind::*};
use anyhow::{Result, ensure};
use verifier::{Digest, K};

pub const ADAPTER: Adapter = Adapter { reference, cases };

// The two framing errors precede Bytecode::new in tests/src/execution.rs.
// Tag 2 means the checked walk still has to run. Tag 0 is reserved for it.
fn reference(id: &str, args: &[Vec<u8>]) -> Result<Vec<u8>> {
    ensure!(id == "verifier.abi" && args.len() == 3);
    let (words, tail) = args[0].as_chunks::<8>();
    if !tail.is_empty() {
        return Ok(b"\x01BytecodeLength".to_vec());
    }
    let Ok(bytes) = args[1].as_slice().try_into() else {
        return Ok(b"\x01PublicInputLength".to_vec());
    };
    let mut response = vec![2];
    response.extend(u32::try_from(words.len())?.to_le_bytes());
    for word in Digest(bytes).words() {
        response.extend(K(word).to_bytes());
    }
    response.extend(u32::try_from(args[2].len())?.to_le_bytes());
    Ok(response)
}

fn inputs(program: usize, public: usize, proof: usize) -> Vec<Vec<u8>> {
    vec![
        vec![0xff; program],
        (0..public).map(|i| i as u8).collect(),
        vec![0x80; proof],
    ]
}

fn cases(id: &str, c: &mut Cases) -> Result<()> {
    ensure!(id == "verifier.abi");
    let probe = inputs(16, 32, 9);
    let expected: Vec<u8> = [2, 2, 0, 0, 0]
        .into_iter()
        .chain(0..32)
        .chain([9, 0, 0, 0])
        .collect();
    c.example(Positive, probe.clone(), Known(expected.clone()))?;
    let mut swapped = expected.clone();
    swapped[5..37].rotate_left(16);
    c.example(Negative, probe.clone(), Forbidden(swapped))?;
    let mut wrong_count = expected;
    wrong_count[1] = 16;
    c.example(Negative, probe.clone(), Forbidden(wrong_count))?;
    for n in 1..8 {
        for public in [0, 31, 32, 33] {
            c.example(
                Negative,
                inputs(8 + n, public, 0),
                Known(b"\x01BytecodeLength".to_vec()),
            )?;
        }
    }
    for n in (0..32).chain([33, 40, 256]) {
        c.example(
            Negative,
            inputs(8, n, 1),
            Known(b"\x01PublicInputLength".to_vec()),
        )?;
    }
    for (words, proof) in [(0u32, 0u32), (1, 1), (255, 255), (256, 256), (257, 65536)] {
        let mut answer = vec![2];
        answer.extend(words.to_le_bytes());
        answer.extend(0..32);
        answer.extend(proof.to_le_bytes());
        c.example(
            Boundary,
            inputs(words as usize * 8, 32, proof as usize),
            Known(answer),
        )?;
    }
    // A correctly framed buffer can still fail program preparation.
    ensure!(matches!(
        verifier::Bytecode::new(&[]),
        Err(verifier::VerifierError::BytecodeShape)
    ));
    c.probe(probe, 41, 0)?;
    let base = [[0, 16], [16, 32], [48, 9], [64, 41], [112, 8]];
    for (name, index, region, status) in [
        ("short-descriptor", 3, [64, 40], -1),
        ("empty-output", 3, [0, 0], -1),
        ("public-overlaps-program", 1, [8, 32], -2),
        ("proof-overlaps-output", 2, [56, 9], -2),
        ("scratch-overlaps-output", 4, [104, 8], -2),
        ("misaligned-empty-scratch", 4, [113, 0], -2),
        ("proof-past-end", 2, [u32::MAX - 7, 9], -2),
        ("output-past-end", 3, [u32::MAX - 39, 41], -2),
    ] {
        let mut regions = base;
        regions[index] = region;
        c.abi_error(name, regions, status);
    }
    c.abi_error(
        "short-bytecode-error",
        [[0, 7], [8, 31], [40, 0], [40, 14], [56, 0]],
        -1,
    );
    c.abi_error(
        "short-public-error",
        [[0, 8], [8, 31], [40, 0], [40, 17], [64, 0]],
        -1,
    );
    c.abi_error(
        "overlap-before-framing",
        [[0, 7], [0, 31], [32, 0], [32, 0], [32, 0]],
        -2,
    );
    c.abi_error(
        "public-ends-at-4g",
        [[0, 0], [u32::MAX - 31, 32], [0, 0], [0, 40], [0, 0]],
        -1,
    );
    c.seeded(|s| {
        let sizes = s.bytes(0, 3);
        let len = usize::from(sizes[0]);
        let program = if s.0 % 4 == 0 { len } else { len / 8 * 8 };
        let public = if s.0 % 4 == 1 {
            usize::from(sizes[1] % 65)
        } else {
            32
        };
        vec![
            s.bytes(1, program),
            s.bytes(2, public),
            s.bytes(3, usize::from(sizes[2])),
        ]
    })
}
