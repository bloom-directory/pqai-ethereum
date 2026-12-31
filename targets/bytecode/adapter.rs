use crate::cases::{Adapter, Answer::*, Cases, Kind::*, Sample};
use anyhow::{Result, bail, ensure};
use components::reference::keccak_hash;
use verifier::layout::{
    BUS_BITS, KECCAK_FLAG_STATE, KECCAK_FLAGS, OP_DEREF, OP_JUMP, OP_KECCAK, OP_MUL, OP_SET, OP_XOR,
};
use verifier::{Bytecode, KECCAK_BYTECODE_FLAG_SLOT, TAG, VerifierError, keccak_flags_are_valid};

pub const ADAPTER: Adapter = Adapter { reference, cases };
const SLOTS: usize = 1 << BUS_BITS;

fn words(bytes: &[u8]) -> Vec<u64> {
    let words = bytes.chunks_exact(8).map(|word| word.try_into().unwrap());
    words.map(u64::from_le_bytes).collect()
}

// Every answer comes from the pinned Bytecode::new. Byte 1 is BytecodeShape.
fn reference(id: &str, args: &[Vec<u8>]) -> Result<Vec<u8>> {
    ensure!(args.len() == 1 && args[0].len() % 8 == 0);
    match (id, Bytecode::new(&words(&args[0]))) {
        ("bytecode.shape", Ok(_)) => Ok(vec![0]),
        ("bytecode.prepare", Ok(program)) => Ok(program.fiat_shamir_iv().to_vec()),
        (_, Err(VerifierError::BytecodeShape)) => Ok(vec![1]),
        (_, result) => bail!("unexpected answer to {id}: {:?}", result.err()),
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

// The IV of the two instructions in the contract. It was also computed without
// the pinned crate.
const KNOWN_IV: [u8; 32] = [
    0x8b, 0xe4, 0x03, 0xfa, 0x81, 0xb3, 0x26, 0x99, 0x18, 0xb9, 0xda, 0xfb, 0xf5, 0xaa, 0xb4, 0x3b,
    0x20, 0xd3, 0x1a, 0xeb, 0x9c, 0x46, 0x7b, 0x5e, 0x9d, 0xf0, 0x2d, 0x95, 0x9e, 0xcd, 0xc5, 0x2e,
];

fn iv_cases(c: &mut Cases, all: &[[u64; SLOTS]; 8]) -> Result<()> {
    let known = [
        [0, 0, 0, 1, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 32, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 8, 0],
    ];
    c.example(Positive, input(&stack(&known), &[]), Known(KNOWN_IV.to_vec()))?;
    for n in [1, 2, 4, 8, 16, 32] {
        let rows = all.repeat(4)[..n].to_vec();
        let program = input(&stack(&rows), &[]);
        let bytes = &program[0][..];
        ensure!(reference("bytecode.prepare", &program)? == keccak_hash(&[TAG, bytes].concat()).0);
        // No tag, the tag last, the tag cut to one word or filled up to two,
        // big-endian words, instruction by instruction, and without the last word.
        let big_endian: Vec<u8> = words(bytes).into_iter().flat_map(u64::to_be_bytes).collect();
        let by_instruction = input(&rows.concat(), &[]).concat();
        for wrong in [
            bytes.to_vec(),
            [bytes, TAG].concat(),
            [&TAG[..8], bytes].concat(),
            [TAG, &[0; 7], bytes].concat(),
            [TAG, &big_endian].concat(),
            [TAG, &by_instruction].concat(),
            [TAG, &bytes[..bytes.len() - 8]].concat(),
        ] {
            // One instruction reads the same in both orders.
            if wrong != [TAG, bytes].concat() {
                c.example(Negative, program.clone(), Forbidden(keccak_hash(&wrong).0.to_vec()))?;
            }
        }
    }
    Ok(())
}

// Valid regions with too little room. Scratch holds 400 bytes for hash_digest,
// the nine bytes of the tag and the input. The memory of an error case holds no
// program, so the capacities have to come before the answer 1.
fn room_cases(c: &mut Cases) {
    const WRAPS: u32 = u32::MAX - 407; // 409 more is 1 in 32 bits
    for [length, output, scratch] in [
        [0, 32, 0],
        [0, 32, 408],
        [8, 32, 409],
        [128, 32, 128],
        [128, 32, 400],
        [128, 32, 409],
        [128, 32, 528],
        [128, 32, 536],
        [1024, 32, 1432],
        [WRAPS, 32, 0],
        [WRAPS, 32, 360],
        [1 << 30, 32, (1 << 30) + 408],
        [HALF, 32, 409],
        [HALF, 32, HALF - 32],
        [128, 0, 4096],
        [128, 1, 4096],
        [128, 31, 4096],
        [128, 31, 536],
    ] {
        let after = length + output.next_multiple_of(8);
        let regions = [[0, length], [length, output], [after, scratch]];
        c.abi_error(&format!("room {regions:?}"), regions, -1);
    }
    // Other valid regions with too little scratch: the output ends where the input
    // starts, scratch ends where the output starts, scratch comes first, an empty
    // input lies inside the output, and the output has more than 2^31 bytes.
    for regions in [
        [[32, 128], [0, 32], [160, 0]],
        [[0, 128], [136, 32], [128, 8]],
        [[16, 128], [144, 32], [0, 8]],
        [[8, 0], [0, 32], [32, 8]],
        [[0, 128], [128, HALF + 8], [HALF + 136, 8]],
    ] {
        c.abi_error(&format!("room {regions:?}"), regions, -1);
    }
}

fn cases(id: &str, c: &mut Cases) -> Result<()> {
    let prepare = id == "bytecode.prepare";
    ensure!((prepare || id == "bytecode.shape") && KECCAK_BYTECODE_FLAG_SLOT == 14);
    // Both milestones accept the same programs, so they share all cases below.
    let answer = |valid: bool| match (prepare, valid) {
        (true, true) => Upstream,
        _ => Known(vec![u8::from(!valid)]),
    };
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
    region_cases(c);
    if prepare {
        c.probe(input(&program, &[]), 32, 409 + 8 * program.len() as u32)?;
        iv_cases(c, &all)?;
        room_cases(c);
    } else {
        c.probe(input(&program, &[]), 1, 0)?;
    }
    // Random instructions. Every other sample has one changed bit.
    let random = |sample: Sample, log: usize| {
        let random = words(&sample.bytes(0, 8 + (8 << log)));
        let rows = random[1..].iter().map(|&word| {
            let mut rows = kinds(word);
            rows[7][14] = legal[(word >> 32) as usize % legal.len()];
            rows[word as usize % 8]
        });
        let program = stack(&rows.collect::<Vec<_>>());
        let at = random[0] as usize % program.len();
        let changed = (sample.0 as u64 % 2) << (random[0] >> 58);
        input(&program, &[(at, program[at] ^ changed)])
    };
    if prepare {
        // 64 to 2^13 instructions, because the IV depends on every one of them.
        for n in 0..256 {
            c.example(Generated, random(Sample(n), 6 + n / 2 % 8), Upstream)?;
        }
    }
    // Up to 32 instructions.
    c.seeded(|sample| {
        let log = sample.0 / 2 % 6;
        random(sample, log)
    })
}
