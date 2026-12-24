use crate::cases::{Adapter, Answer::*, Cases, Kind::*, Sample};
use anyhow::{Result, bail, ensure};
use components::reference::{Digest, Transcript, keccak_hash};

pub const ADAPTER: Adapter = Adapter { reference, cases };

// Upstream's VECTORS in hash.rs that are whole words, for the bytes 0, 1, 2, ...
const VECTORS: [(usize, &str); 6] = [
    (0, "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"),
    (128, "ed4c9adc183fb8cb025b1500ec3eeae1b45517314441a187605de1bb8a64726e"),
    (136, "7ce759f1ab7f9ce437719970c26b0a66ff11fe3e38e17df89cf5d29c7d7f807e"),
    (200, "bfb0aa97863e797943cf7c33bb7e880bb4543f3d2703c0923c6901c2af57b890"),
    (272, "fdf2ec49e749960d3c8521a0219af8d03e30e2b3bf19bd16150ee0eaf133d66e"),
    (512, "f55ba327291604f0e5be6651752398b7be2331aad65f5763ce067df95cc13be1"),
];

// The crate exports neither hash_leaf nor hash_pair, so both run inside an
// opening. It opens one leaf in each half of a tree. A leaf is `zeros` zero
// words, which upstream itself adds, and the row. The last sibling on one path
// is the node over the other half. The opening is unchecked and needs no root.
fn half(height: usize, index: u64, zeros: usize, row: &[u8], sibling: &[u8]) -> Result<Vec<u8>> {
    let proof = [sibling, sibling, row, row].concat();
    let queries = [index, index + (1 << (height - 1))];
    let words = row.len() / 8;
    let zero = Digest([0; 32]);
    let mut reader = Transcript::new(&proof, zero, zero, false);
    reader.merkle(zero, height, &queries, words, zeros + words)?;
    Ok(reader.finish()?.openings[0][0].siblings[height - 1].to_vec())
}

// Half a tree of height one is a leaf.
fn hash_leaf(zeros: usize, row: &[u8]) -> Result<Vec<u8>> {
    half(1, 0, zeros, row, &[])
}

// Half a tree of height two is the node above a leaf and the sibling from the
// proof. An even index puts the leaf on the left.
fn hash_pair(leaf: &[u8], sibling: &[u8], index: usize) -> Result<Vec<u8>> {
    half(2, index as u64, 0, leaf, sibling)
}

fn reference(id: &str, args: &[Vec<u8>]) -> Result<Vec<u8>> {
    let [left, right] = args else {
        bail!("expected two parts");
    };
    ensure!(id == "merkle.hash" && left.len() % 8 == 0 && right.len() % 8 == 0);
    let image = args.concat();
    let zeros = if left.iter().all(|&byte| byte == 0) { left.len() } else { 0 };
    let digest = hash_leaf(zeros / 8, &image[zeros..])?;
    ensure!(digest == keccak_hash(&image).0, "a leaf is no longer hashed as its bytes");
    Ok(digest)
}

fn cases(id: &str, c: &mut Cases) -> Result<()> {
    ensure!(id == "merkle.hash");
    let random = |stream: usize, words: usize| Sample(0).bytes(stream, 8 * words);
    for (len, hex) in VECTORS {
        let image: Vec<u8> = (0..len).map(|i| i as u8).collect();
        let byte = |i: usize| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16);
        let digest = (0..32).map(byte).collect::<Result<Vec<_>, _>>()?;
        for cut in (0..=len).step_by(8) {
            let parts = vec![image[..cut].to_vec(), image[cut..].to_vec()];
            c.example(Boundary, parts, Known(digest.clone()))?;
        }
    }
    // Nodes from hash_pair, with the digest of a leaf on either side. One child
    // alone or twice, exchanged children and big-endian words are wrong.
    for i in 0..16 {
        let (leaf, sibling) = (random(1, i), random(2 + i, 4));
        let node = hash_pair(&leaf, &sibling, i % 2)?;
        let mut children = vec![hash_leaf(0, &leaf)?, sibling];
        children.rotate_left(i % 2);
        c.example(Positive, children.clone(), Known(node))?;
        let [left, right] = [&children[0][..], &children[1]];
        let mut big_endian = children.concat();
        big_endian.chunks_mut(8).for_each(|word| word.reverse());
        let exchanged = [right, left].concat();
        for wrong in [left.to_vec(), right.to_vec(), left.repeat(2), exchanged, big_endian] {
            c.example(Negative, children.clone(), Forbidden(hash_leaf(0, &wrong)?))?;
        }
    }
    // WHIR has leaves of 48 words, and of 64 words that can start with zeros.
    c.example(Positive, vec![vec![], random(20, 48)], Upstream)?;
    for zeros in 1..=64 {
        let row = random(20, 64 - zeros);
        let without_zeros = hash_leaf(0, &row)?;
        c.example(Negative, vec![vec![0; 8 * zeros], row], Forbidden(without_zeros))?;
    }
    // All pairs of lengths up to 20 words. A block has 17.
    for left in 0..=20 {
        for right in 0..=20 {
            c.example(Generated, vec![random(21, left), random(22, right)], Upstream)?;
        }
    }
    // Neither length fits in 16 bits.
    c.example(Generated, vec![random(23, 8200), random(24, 8300)], Upstream)?;
    // Two lengths above 400 bytes that differ. At the minimum of scratch, a rule
    // that forgets a part, counts one twice or caps one at 400 fails.
    c.probe(vec![vec![0; 8 * 52], random(25, 57)], 32, 400 + 8 * (52 + 57))?;
    region_cases(c);
    c.seeded(|sample| {
        let shape = sample.bytes(0, 2);
        let [left, right] = [shape[0] % 40, shape[1] % 80].map(|words| 8 * usize::from(words));
        let prefix = if sample.0 % 2 == 0 { vec![0; left] } else { sample.bytes(1, left) };
        vec![prefix, sample.bytes(2, right)]
    })
}

const HALF: u32 = 1 << 31;
const LAST: u32 = u32::MAX - 7; // the start of the last word in memory

// Two regions [start, length]. They overlap in nine ways: the second one starts
// before, with or after the first, and ends before, with or after it. One way is
// here twice, because a length of 2^31 is 0 when it is cut to fewer bits. The last
// five rows are valid: an empty region inside the other one, and two that meet.
const PAIRS: [[[u32; 2]; 2]; 15] = [
    [[LAST - 8, 16], [LAST - 16, 9]],
    [[LAST, 8], [LAST - 8, 16]],
    [[HALF, 1], [0, u32::MAX]],
    [[0, LAST], [0, 1]],
    [[0, 32], [0, 32]],
    [[0, 1], [0, LAST]],
    [[0, 1], [0, HALF]],
    [[0, LAST], [HALF, 7]],
    [[HALF, HALF], [LAST, 8]],
    [[8, 9], [16, LAST - 8]],
    [[8, 0], [0, 32]],
    [[0, 32], [8, 0]],
    [[8, LAST], [0, 8]],
    [[HALF - 8, 1], [HALF, 1]],
    [[HALF, 1], [HALF - 8, 1]],
];

// Regions are left, right, output and scratch. The name of a case is its regions.
// Output or scratch is always too small, so -2 has to come before the capacity.
fn region_cases(c: &mut Cases) {
    let mut case = |r: [[u32; 2]; 4], status| c.abi_error(&format!("{r:?}"), r, status);
    for (i, j) in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] {
        for (row, [first, second]) in PAIRS.into_iter().enumerate() {
            let mut regions = [[0; 2]; 4];
            (regions[i], regions[j]) = (first, second);
            for [_, length] in &mut regions[..2] {
                *length = length.checked_next_multiple_of(8).unwrap_or(LAST);
            }
            case(regions, if row < 10 { -2 } else { -1 });
        }
    }
    // Every start and input length is a multiple of eight. Each one is off by 1, 2
    // and 4 alone, and any two by 4 together, which adds up to eight.
    let fields = [(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (1, 1)];
    for (n, (i, x)) in fields.into_iter().enumerate() {
        let valid = [[4096, 1024], [8192, 1024], [12288, 0], [16384, 0]];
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
    // The start of an empty input is a multiple of eight as well.
    case([[4, 0], [8192, 1024], [12288, 0], [16384, 0]], -2);
    case([[4096, 1024], [4, 0], [12288, 0], [16384, 0]], -2);
    // Ends past 2^32, then the longest output and empty regions.
    for i in 0..4 {
        let [short, long] = if i < 2 { [16, LAST] } else { [9, u32::MAX] };
        for past in [[LAST, short], [16, long], [HALF + 8, HALF]] {
            let mut regions = [[0; 2]; 4];
            regions[i] = past;
            case(regions, -2);
        }
    }
    case([[0, 0], [0, 0], [0, u32::MAX], [8, 1]], -2);
    case([[0, 0]; 4], -1);
    case([[8, 0], [16, 0], [24, 0], [32, 0]], -1);
    // Scratch holds 400 bytes and both parts. 400 + HUGE is 8 in 32 bits. A rule
    // that caps a part below 2^29 or cuts it to fewer bits asks for too little.
    const HUGE: u32 = u32::MAX - 391;
    for [left, right, scratch] in [
        [0, 0, 399],
        [8, 0, 400],
        [8, 0, 407],
        [504, 8, 504],
        [0, HUGE, 0],
        [0, HUGE, 360],
        [HUGE, 0, 360],
        [1 << 29, 0, (1 << 29) + 399],
        [1 << 29, (1 << 29) + 8, (1 << 30) + 407],
        [HALF, 8, 408],
        [8, HALF, 408],
    ] {
        let end = left + right;
        case([[0, left], [left, right], [end, 32], [end + 32, scratch]], -1);
    }
}
