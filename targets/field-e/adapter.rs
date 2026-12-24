// Upstream exposes E::to_bytes and reads E only inside its private proof
// transcript, as three little-endian u64 words in c0, c1, c2 order.
use crate::cases::{Adapter, Answer::*, Cases, Kind::*};
use anyhow::{Context, Result, bail, ensure};
use verifier::{E, K};

// Scaled sits in a private module, and components::reference does not re-export
// it. Until a maintenance change adds it to that list, compile the pinned file
// by path for this cross-check. The expected bytes come from the public crate.
#[allow(dead_code)]
#[rustfmt::skip]
#[path = "../../tests/target/leanVM/crates/verifier/src/field.rs"]
mod field;

pub const ADAPTER: Adapter = Adapter { reference, cases };

fn cases(id: &str, c: &mut Cases) -> Result<()> {
    if id == "field-e.add" {
        return add_cases(c);
    }
    if id == "field-e.mul" {
        return mul_cases(c);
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
        ("field-e.mul", [x, y]) => Ok(product(decode(x)?, decode(y)?)?.to_bytes().to_vec()),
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

fn limbs(x: E) -> [u64; 3] {
    [x.c0, x.c1, x.c2]
}

// Rust multiplies E by E, E by K, and E by a Scaled table. Check every route
// that applies against direct convolution, so the export meets all of them.
fn product(a: E, b: E) -> Result<E> {
    let mut d = [K::ZERO; 5];
    for (i, x) in limbs(a).into_iter().enumerate() {
        for (j, y) in limbs(b).into_iter().enumerate() {
            d[i + j] = d[i + j] + K(x) * K(y);
        }
    }
    // y^3 = y + 1 and y^4 = y^2 + y.
    let [d0, d1, d2, d3, d4] = d;
    let direct = E::new((d0 + d3).0, (d1 + d3 + d4).0, (d2 + d4).0);
    ensure!(a * b == direct, "E times E disagrees with convolution");
    for (fixed, other) in [(a, b), (b, a)] {
        let [f, o] = [fixed, other].map(|x| field::E::new(x.c0, x.c1, x.c2));
        ensure!(
            field::Scaled::new(f).mul(o).to_bytes() == direct.to_bytes(),
            "Scaled disagrees with convolution"
        );
        let scalar = K(other.c0);
        ensure!(
            other != E::from(scalar) || fixed * scalar == direct,
            "E times K disagrees with convolution"
        );
    }
    Ok(a * b)
}

fn mul_cases(c: &mut Cases) -> Result<()> {
    let bytes = |x: [u64; 3]| x.map(u64::to_le_bytes).concat();
    let encode = |x: E| x.to_bytes().to_vec();
    // y^i times y^j is y^(i + j), where y^3 = y + 1 and y^4 = y^2 + y.
    let powers = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 0], [0, 1, 1]].map(bytes);
    for i in 0..3 {
        for j in 0..3 {
            c.example(
                Positive,
                vec![powers[i].clone(), powers[j].clone()],
                Known(powers[i + j].clone()),
            )?;
        }
    }
    // A wrong modulus, y^3 lost, y^4 lost, and each half of y^4 alone.
    for (i, j, wrong) in [
        (1, 2, [1, 0, 1]),
        (1, 2, [0, 0, 0]),
        (2, 2, [0, 0, 0]),
        (2, 2, [0, 1, 0]),
        (2, 2, [0, 0, 1]),
    ] {
        c.example(
            Negative,
            vec![powers[i].clone(), powers[j].clone()],
            Forbidden(bytes(wrong)),
        )?;
    }
    upstream(c)?;

    let a = decode(&(0..24).collect::<Vec<u8>>())?;
    let b = E::new(0x0123456789abcdef, 0xf0e1d2c3b4a59687, 0x8000000000000001);
    let dense = vec![encode(a), encode(b)];
    let [c0, c1, c2] = limbs(a * b);
    for wrong in [
        [c0, c2, c1],
        [c2, c1, c0],
        [c0, c1, c2].map(u64::swap_bytes),
        // Limbs multiplied pairwise, without the cross terms.
        limbs(E::new(
            (K(a.c0) * K(b.c0)).0,
            (K(a.c1) * K(b.c1)).0,
            (K(a.c2) * K(b.c2)).0,
        )),
    ] {
        c.example(Negative, dense.clone(), Forbidden(bytes(wrong)))?;
    }

    // Multiplying by x stays inside each limb: x^64 is 0x1b.
    let x = encode(E::from(K(2)));
    c.example(
        Boundary,
        vec![bytes([1, 2, 1 << 63]), x.clone()],
        Known(bytes([2, 4, 0x1b])),
    )?;
    // Scaling must reach every limb, and K must embed in the first one.
    for wrong in [
        E::new((K(b.c0) * K(2)).0, b.c1, b.c2),
        b * E::new(0, 2, 0),
        b * E::new(0, 0, 2),
    ] {
        c.example(
            Negative,
            vec![encode(b), x.clone()],
            Forbidden(encode(wrong)),
        )?;
    }
    for k in [0, 1, u64::MAX, 1 << 63, b.c0].map(K) {
        for e in [a, b, E::from(K(b.c1))] {
            let [e, k, scaled] = [e, E::from(k), e * k].map(encode);
            c.example(Boundary, vec![e.clone(), k.clone()], Known(scaled.clone()))?;
            c.example(Boundary, vec![k, e], Known(scaled))?;
        }
    }

    // Upstream's corner operands for both folds of the reduction in K, in
    // every pair of limbs.
    let corners = [1, u64::MAX, 1 << 63, 0xf000000000000000, 0x1b];
    for (i, j) in (0..9).map(|n| (n / 3, n % 3)) {
        for x in corners {
            for y in corners {
                let [mut left, mut right] = [[0; 3]; 2];
                left[i] = x;
                right[j] = y;
                c.example(Boundary, vec![bytes(left), bytes(right)], Upstream)?;
            }
        }
    }
    c.example(Boundary, vec![vec![255; 24], vec![255; 24]], Upstream)?;
    // Each single bit of one operand against a dense other operand.
    for bit in 0..192 {
        let mut single = vec![0; 24];
        single[bit / 8] = 1 << (bit % 8);
        c.example(Generated, vec![single.clone(), encode(b)], Upstream)?;
        c.example(Generated, vec![encode(b), single], Upstream)?;
    }

    // The product is one, so a zero limb that is never written shows up.
    c.probe(vec![encode(a), encode(a.inv())], 24, 0)?;
    mul_errors(c);
    // Two in four samples embed one operand and so test scaling.
    c.seeded(|sample| {
        let mut pair = vec![sample.bytes(0, 24), sample.bytes(1, 24)];
        if let Some(embedded) = pair.get_mut(sample.0 % 4) {
            embedded[8..].fill(0);
        }
        pair
    })
}

// Regions that the runner's layouts leave out. They shift a start by one byte
// only, and they start a later argument inside an earlier one, never the
// reverse. Each invalid case breaks one rule for one region or one pair. Many
// of them have a short output too, so -2 must also come before -1.
fn mul_errors(c: &mut Cases) {
    let names = ["left", "right", "output", "scratch"];
    let last = 4294967288; // 2^32 - 8, the last aligned address
    let mut invalid = |name: String, regions: [[u32; 2]; 4]| c.abi_error(&name, regions, -2);
    // Only 24 bytes are an element. A word of K has to be embedded first.
    for length in [0, 8, 16, 23, 25, 32, 48] {
        let room = if length == 8 { 0 } else { 24 };
        invalid(
            format!("left-length-{length}"),
            [[0, length], [48, 24], [72, room], [96, 0]],
        );
        invalid(
            format!("right-length-{length}"),
            [[0, 24], [24, length], [72, room], [96, 0]],
        );
    }
    for (i, name) in names.into_iter().enumerate() {
        // Two and four bytes off is not aligned, not even for an empty region.
        for (shift, size) in [(2, 24), (4, 0)] {
            let mut regions = [[0, 24], [32, 24], [64, size], [96, size]];
            regions[i][0] += shift;
            invalid(format!("{name}-off-by-{shift}"), regions);
        }
        // Output and scratch end one byte past 2^32, the inputs eight.
        let mut regions = [[0, 24], [24, 24], [48, 17], [72, 17]];
        regions[i][0] = last - 8;
        invalid(format!("{name}-past-4g"), regions);
    }
    // The declared capacity counts, not the 24 bytes that are written.
    invalid(
        "long-output-past-4g".into(),
        [[0, 24], [24, 24], [48, u32::MAX], [0, 0]],
    );
    invalid(
        "long-scratch-past-4g".into(),
        [[0, 24], [24, 24], [48, 24], [72, u32::MAX]],
    );
    // Overlaps in one pair at a time. The other inputs take the first free
    // addresses, the other output or scratch is empty.
    let pair = |free: u32, i: usize, first: [u32; 2], j: usize, second: [u32; 2]| {
        let mut inputs = [free, free + 24].into_iter();
        std::array::from_fn(|k| match k {
            _ if k == i => first,
            _ if k == j => second,
            0 | 1 => [inputs.next().unwrap(), 24],
            _ => [0, 0],
        })
    };
    for (i, x) in names.into_iter().enumerate() {
        for (j, y) in names.into_iter().enumerate().filter(|&(j, _)| j != i) {
            // The first region runs into the second, which ends at 2^32. If
            // the first is the later argument and longer than 24 bytes, only
            // its last word does.
            let room = if i < j { 16 } else { 40 };
            let size = |k| if k < 2 { 24 } else { room };
            let start = last - size(j) + 8;
            let before = [start + 8 - size(i), size(i)];
            invalid(
                format!("{x}-runs-into-{y}"),
                pair(0, i, before, j, [start, size(j)]),
            );
            // At zero, a check that reads a start as a length finds it empty.
            if i < j {
                invalid(
                    format!("{x}-and-{y}-at-0"),
                    pair(24, i, [0, size(i)], j, [0, size(j)]),
                );
            }
            // A small output or scratch can lie strictly inside an input. A
            // check of the first and last byte of the input alone misses it.
            if i < 2 && j >= 2 {
                invalid(format!("{y}-inside-{x}"), pair(24, i, [0, 24], j, [8, 8]));
            }
            // Output or scratch takes nearly all memory. In 32 bits or read
            // as signed, its end would be zero.
            if i >= 2 {
                invalid(
                    format!("long-{x}-over-{y}"),
                    pair(0, i, [48, last - 40], j, [56, 24]),
                );
            }
        }
    }
    // Every way in which two regions can overlap: the second one starts before,
    // with or after the first, and ends before, with or after it, each time with
    // the smallest length for that start. An output exactly on an input is an
    // in-place call. Two inputs have 24 bytes, so only three ways exist for them.
    for (i, j) in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] {
        for (start, lengths) in [(0, [9, 32, 33]), (8, [1, 24, 25]), (16, [1, 16, 17])] {
            let lengths: &[u32] = if j == 1 { &[24] } else { &lengths };
            for &length in lengths {
                invalid(
                    format!("overlap-{}-{}-{start}-{length}", names[i], names[j]),
                    pair(40, i, [8, 24], j, [start, length]),
                );
            }
        }
    }
    // Valid regions with a short output. An empty region may lie inside
    // another one, and regions may touch in any order.
    let mut short = |name: &str, regions: [[u32; 2]; 4]| c.abi_error(name, regions, -1);
    short("empty-in-inputs", [[0, 24], [24, 24], [32, 0], [8, 0]]);
    short("empty-crosswise", [[0, 24], [24, 24], [8, 0], [32, 0]]);
    // Equal starts are no overlap when a region is empty, not even at zero.
    short("empty-at-starts", [[0, 24], [24, 24], [24, 0], [0, 0]]);
    short("empty-at-other-starts", [[0, 24], [24, 24], [0, 0], [24, 0]]);
    short("output-at-scratch", [[0, 24], [24, 24], [48, 0], [48, 16]]);
    short("output-in-scratch", [[0, 24], [24, 24], [56, 0], [48, 16]]);
    short("scratch-in-output", [[0, 24], [24, 24], [48, 16], [56, 0]]);
    short("descending", [[48, 24], [24, 24], [8, 16], [0, 8]]);
    short("interleaved", [[32, 24], [0, 24], [56, 16], [24, 8]]);
    short(
        "interleaved-at-4g",
        [[16, 24], [48, 24], [0, 16], [40, 8]].map(|[start, size]| [last - 64 + start, size]),
    );
    short(
        "long-scratch",
        [[0, 24], [24, 24], [48, 16], [64, last - 120]],
    );
}

// Rows of a, b, a * b and a * a, from the pinned source as in field-k.
fn upstream(c: &mut Cases) -> Result<()> {
    let source = include_str!("../../tests/target/leanVM/crates/verifier/src/field.rs");
    let table = source
        .split_once("const E_VECTORS:")
        .and_then(|(_, rest)| rest.split_once("];"))
        .context("review upstream E_VECTORS")?
        .0;
    let words = table
        .split("0x")
        .skip(1)
        .map(|v| u64::from_str_radix(v.split([',', ']']).next().unwrap_or(v), 16))
        .collect::<Result<Vec<_>, _>>()?;
    ensure!(words.len() == 48, "review upstream E_VECTORS coverage");
    for row in words.chunks_exact(12) {
        let [a, b, product, square] =
            std::array::from_fn(|i| [0, 1, 2].map(|j| row[3 * i + j].to_le_bytes()).concat());
        c.example(Positive, vec![a.clone(), b.clone()], Known(product.clone()))?;
        c.example(Positive, vec![b, a.clone()], Known(product))?;
        c.example(Positive, vec![a.clone(), a], Known(square))?;
    }
    Ok(())
}
