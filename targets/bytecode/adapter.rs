use crate::cases::{Adapter, Answer::*, Cases, Kind::*};
use anyhow::{Result, bail, ensure};
use verifier::layout::{
    BUS_BITS, KECCAK_FLAG_STATE, KECCAK_FLAGS, OP_DEREF, OP_JUMP, OP_KECCAK, OP_MUL, OP_SET, OP_XOR,
};
use verifier::{Bytecode, KECCAK_BYTECODE_FLAG_SLOT, VerifierError, keccak_flags_are_valid};

pub const ADAPTER: Adapter = Adapter { reference, cases };
const SLOTS: usize = 1 << BUS_BITS;

fn words(bytes: &[u8]) -> Vec<u64> {
    let words = bytes.chunks_exact(8).map(|word| word.try_into().unwrap());
    words.map(u64::from_le_bytes).collect()
}

// Every answer comes from the pinned Bytecode::new. Byte 1 is BytecodeShape.
fn reference(id: &str, args: &[Vec<u8>]) -> Result<Vec<u8>> {
    ensure!(id == "bytecode.shape" && args.len() == 1 && args[0].len() % 8 == 0);
    match Bytecode::new(&words(&args[0])) {
        Ok(_) => Ok(vec![0]),
        Err(VerifierError::BytecodeShape) => Ok(vec![1]),
        Err(e) => bail!("unexpected upstream error: {e:?}"),
    }
}

// One valid instruction of each kind, with the word o in every free slot.
fn kinds(o: u64) -> [[u64; SLOTS]; 8] {
    let ops = [OP_XOR, OP_MUL, OP_SET, OP_DEREF, OP_JUMP, OP_KECCAK];
    let [xor, mul, set, deref, jump, keccak] = ops.map(|op| 1 << op);
    let state = 1 << KECCAK_FLAG_STATE;
    [
        [0, 0, 0, xor, o, o, o, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, mul, o, o, o, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, set, o, o, o, o, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, deref, o, o, o, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, deref, o, o, o, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, deref, o, o, o, 0, 1, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, jump, o, o, o, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, keccak, o, o, o, o, o, o, o, o, o, o, state, 0],
    ]
}

// Slot s of instruction pc is word s * n + pc.
fn stack(rows: &[[u64; SLOTS]]) -> Vec<u64> {
    let slot = |s: usize| rows.iter().map(move |row| row[s]);
    (0..SLOTS).flat_map(slot).collect()
}

// The words as bytes, after some changes. A change is a place and its new word.
fn input(words: &[u64], changes: &[(usize, u64)]) -> Vec<Vec<u8>> {
    let mut words = words.to_vec();
    for &(at, word) in changes {
        words[at] = word;
    }
    vec![words.into_iter().flat_map(u64::to_le_bytes).collect()]
}

const HALF: u32 = 1 << 31;
const LAST: u32 = u32::MAX - 7; // the start of the last word in memory

// Two regions [start, length] overlap in nine ways. The second one starts before,
// with or after the first, and ends before, with or after it. One way is listed
// twice, because a length of 2^31 is 0 when it is cut to fewer bits.
const OVERLAPS: [[[u32; 2]; 2]; 10] = [
    [[LAST, 8], [LAST - 8, 9]],
    [[8, HALF], [0, HALF + 8]],
    [[HALF, 1], [0, u32::MAX]],
    [[0, LAST], [0, 1]],
    [[0, 32], [0, 32]],
    [[0, 1], [0, LAST]],
    [[0, 1], [0, HALF]],
    [[0, LAST], [HALF, 7]],
    [[HALF, HALF], [LAST, 8]],
    [[8, 9], [16, LAST - 8]],
];

// Regions are input, output and scratch. The name of a case is its regions. An
// empty output is also too small, so -2 has to come before the capacity.
fn region_cases(c: &mut Cases) {
    let mut case = |regions: [[u32; 2]; 3], status| {
        c.abi_error(&format!("{regions:?}"), regions, status);
    };
    for (i, j) in [(0, 1), (0, 2), (1, 2)] {
        for [mut first, second] in OVERLAPS {
            if i == 0 {
                first[1] = first[1].next_multiple_of(8);
            }
            let mut regions = [[0; 2]; 3];
            (regions[i], regions[j]) = (first, second);
            case(regions, -2);
        }
    }
    // Every start and the input length are multiples of eight. Each one is off by
    // 1, 2 and 4 alone, and any two by 4 together, which adds up to eight.
    let fields = [(0, 0), (1, 0), (2, 0), (0, 1)];
    for (n, (i, x)) in fields.into_iter().enumerate() {
        let valid = [[4096, 1024], [8192, 0], [12288, 0]];
        for by in [1, 2, 4] {
            let mut regions = valid;
            regions[i][x] += by;
            case(regions, -2);
        }
        for &(j, y) in &fields[..n] {
            let mut regions = valid;
            regions[i][x] += 4;
            regions[j][y] += 4;
            case(regions, -2);
        }
    }
    // Ends past 2^32, the longest output, an empty input off by four, then valid
    // regions. An error case can show those only with an empty output.
    for (regions, status) in [
        ([[LAST, 16], [0, 0], [0, 0]], -2),
        ([[16, LAST], [0, 0], [0, 0]], -2),
        ([[HALF + 8, HALF], [0, 0], [0, 0]], -2),
        ([[0, 0], [LAST, 9], [0, 0]], -2),
        ([[0, 0], [16, u32::MAX], [0, 0]], -2),
        ([[0, 0], [HALF + 8, HALF], [0, 0]], -2),
        ([[0, 0], [0, 0], [LAST, 9]], -2),
        ([[0, 0], [0, 0], [16, u32::MAX]], -2),
        ([[0, 0], [0, 0], [HALF + 8, HALF]], -2),
        ([[0, 0], [0, u32::MAX], [8, 1]], -2),
        ([[4, 0], [0, 0], [0, 0]], -2),
        ([[0, 0], [0, 0], [0, 0]], -1),
        ([[0, 32], [8, 0], [0, 0]], -1),
        ([[0, 0], [8, 0], [0, 32]], -1),
        ([[8, 0], [0, 0], [0, 32]], -1),
        ([[0, 32], [0, 0], [8, 0]], -1),
        ([[8, LAST], [0, 0], [0, 8]], -1),
        ([[HALF - 8, 8], [0, 0], [HALF, 1]], -1),
        ([[HALF, 8], [0, 0], [8, 1]], -1),
    ] {
        case(regions, status);
    }
}

fn cases(id: &str, c: &mut Cases) -> Result<()> {
    ensure!(id == "bytecode.shape" && KECCAK_BYTECODE_FLAG_SLOT == 14);
    let answer = |valid: bool| Known(vec![u8::from(!valid)]);
    for operand in [0, 7, u64::MAX] {
        c.example(Positive, input(&stack(&kinds(operand)), &[]), answer(true))?;
    }
    // The same instructions one after the other are no program.
    let all = kinds(7);
    c.example(Negative, input(&all.concat(), &[]), answer(false))?;
    // Every bit of eight instructions, and one bit of every word at other sizes.
    let many = all.repeat(1 << 10);
    for (n, step) in [(8, 1), (1, 64), (2, 64), (4, 64), (16, 64)] {
        let program = stack(&many[..n]);
        for bit in (0..64 * program.len()).step_by(step) {
            let change = (bit / 64, program[bit / 64] ^ (1 << (bit % 64)));
            c.example(Generated, input(&program, &[change]), Upstream)?;
        }
    }
    // The last of 2^17 words, too many for a 16-bit index.
    let large = stack(&many);
    c.example(Negative, input(&large, &[(large.len() - 1, 1)]), answer(false))?;
    // Two changes in one instruction or in one slot, which cancel out in a sum.
    let program = stack(&all);
    for i in 0..program.len() {
        for j in (0..i).filter(|j| i / 8 == j / 8 || i % 8 == j % 8) {
            let changes = [i, j].map(|at| (at, program[at] ^ (1 << 63)));
            c.example(Generated, input(&program, &changes), Upstream)?;
        }
    }
    // Small numbers and single bits as the opcode of each kind.
    for row in all {
        for opcode in (0..=70).chain((0..64).map(|bit| 1 << bit)) {
            c.example(Generated, input(&row, &[(3, opcode)]), Upstream)?;
        }
    }
    // Every KECCAK flag word below 2^13, and words with a higher bit. The contract
    // lists the same 33 legal words.
    let mut legal = vec![8, 9, 10, 11, 12, 14];
    legal.extend((4..KECCAK_FLAGS).flat_map(|mode| [0, 1, 4].map(|low| low + (1 << mode))));
    let high = (KECCAK_FLAGS..64).flat_map(|bit| [0, 1, 4, 8, 16, 32].map(|low| low + (1 << bit)));
    for word in (0..1 << KECCAK_FLAGS).chain(high) {
        let valid = legal.contains(&word);
        ensure!(keccak_flags_are_valid(word) == valid, "review flag word {word}");
        c.example(Generated, input(&all[7], &[(14, word)]), answer(valid))?;
    }
    // Up to 17 valid instructions and 2^13, followed by up to 15 further words.
    for n in (0..=17).chain([1 << 13]) {
        for further in 0..SLOTS {
            let words = [stack(&many[..n]), vec![0; further]].concat();
            let valid = n.is_power_of_two() && further == 0;
            c.example(Boundary, input(&words, &[]), answer(valid))?;
        }
    }
    c.probe(input(&program, &[]), 1, 0)?;
    region_cases(c);
    // Up to 32 random instructions. Every other sample has one changed bit.
    c.seeded(|sample| {
        let random = words(&sample.bytes(0, 8 + (8 << (sample.0 / 2 % 6))));
        let rows = random[1..].iter().map(|&word| {
            let mut rows = kinds(word);
            rows[7][14] = legal[(word >> 32) as usize % legal.len()];
            rows[word as usize % 8]
        });
        let program = stack(&rows.collect::<Vec<_>>());
        let at = random[0] as usize % program.len();
        let changed = (sample.0 as u64 % 2) << (random[0] >> 58);
        input(&program, &[(at, program[at] ^ changed)])
    })
}
