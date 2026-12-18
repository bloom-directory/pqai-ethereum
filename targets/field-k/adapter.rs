// Bind the public operations directly. The independent known answers are
// read from the same pinned source as the compiled verifier crate.
use crate::cases::{Adapter, Answer::*, Cases, Kind::*};
use anyhow::{Result, bail, ensure};
use verifier::K;

pub const ADAPTER: Adapter = Adapter { reference, cases };

fn reference(operation: &str, args: &[Vec<u8>]) -> Result<Vec<u8>> {
    if matches!(operation, "field-k.square" | "field-k.inv") {
        ensure!(args.len() == 1);
        let x = K(u64::from_le_bytes(args[0].as_slice().try_into()?));
        if operation == "field-k.inv" {
            let y = x.inv();
            if x == K::ZERO {
                ensure!(y == K::ZERO, "K::inv must map zero to zero");
            } else {
                ensure!(x * y == K::ONE, "K::inv failed the product check for {x:?}");
            }
            return Ok(y.to_bytes().to_vec());
        }
        let square = x.square();
        ensure!(
            square == x * x,
            "K::square disagrees with multiplication for {x:?}"
        );
        return Ok(square.to_bytes().to_vec());
    }
    ensure!(args.len() == 2);
    let x = K(u64::from_le_bytes(args[0].as_slice().try_into()?));
    let y = K(u64::from_le_bytes(args[1].as_slice().try_into()?));
    let result = match operation {
        "field-k.add" => x + y,
        "field-k.mul" => x * y,
        _ => bail!("unknown K operation {operation}"),
    };
    Ok(result.to_bytes().to_vec())
}

fn pair(x: u64, y: u64) -> Vec<Vec<u8>> {
    vec![x.to_le_bytes().to_vec(), y.to_le_bytes().to_vec()]
}

fn upstream(c: &mut Cases) -> Result<()> {
    let source = include_str!("../../tests/target/leanVM/crates/verifier/src/field.rs");
    let (_, table) = source
        .split_once("const K_VECTORS:")
        .expect("review upstream K_VECTORS");
    let mut rows = 0;
    for line in table.lines().skip(1) {
        let line = line.trim();
        if line == "];" {
            break;
        }
        let values = line
            .trim_start_matches('(')
            .trim_end_matches("),")
            .split(", ")
            .map(|v| u64::from_str_radix(v.trim_start_matches("0x"), 16))
            .collect::<Result<Vec<_>, _>>()?;
        let [x, y, answer] = values[..] else {
            bail!("review upstream K_VECTORS format")
        };
        c.example(Positive, pair(x, y), Known(answer.to_le_bytes().to_vec()))?;
        rows += 1;
    }
    ensure!(rows == 3, "review upstream K_VECTORS coverage");
    Ok(())
}

fn square_cases(c: &mut Cases) -> Result<()> {
    let input = |x: u64| vec![x.to_le_bytes().to_vec()];
    let known = |x: u64| Known(x.to_le_bytes().to_vec());
    c.example(Boundary, input(0), known(0))?;
    c.example(Boundary, input(1), known(1))?;
    // (X + 1)^2 = X^2 + 1. Integer multiplication would return 9.
    c.example(Positive, input(3), known(5))?;
    c.example(Negative, input(3), Forbidden(9_u64.to_le_bytes().to_vec()))?;
    // X^64 reduces to X^4 + X^3 + X + 1 rather than wrapping to zero.
    c.example(Boundary, input(1 << 32), known(0x1b))?;
    c.example(
        Negative,
        input(1 << 32),
        Forbidden(0_u64.to_le_bytes().to_vec()),
    )?;
    for bit in 0..64 {
        c.example(Generated, input(1 << bit), Upstream)?;
    }
    for x in [
        u64::MAX,
        0xaaaa_aaaa_aaaa_aaaa,
        0x5555_5555_5555_5555,
        0xf000_0000_0000_001b,
    ] {
        c.example(Generated, input(x), Upstream)?;
    }
    c.seeded(|sample| vec![sample.bytes(0, 8)])
}

fn inv_cases(c: &mut Cases) -> Result<()> {
    let input = |x: u64| vec![x.to_le_bytes().to_vec()];
    let known = |x: u64| Known(x.to_le_bytes().to_vec());
    c.example(Boundary, input(0), known(0))?;
    c.example(Boundary, input(1), known(1))?;
    // X times (X^63 + X^3 + X^2 + 1) reduces to 1.
    let inverse_x = 0x8000_0000_0000_000d;
    c.example(Positive, input(2), known(inverse_x))?;
    c.example(Positive, input(inverse_x), known(2))?;
    for (x, wrong) in [(0, 1_u64), (2, 0), (2, 2), (2, 4), (2, 0xd)] {
        c.example(Negative, input(x), Forbidden(wrong.to_le_bytes().to_vec()))?;
    }
    for bit in 0..64 {
        c.example(Generated, input(1 << bit), Upstream)?;
    }
    for x in [
        u64::MAX,
        0xaaaa_aaaa_aaaa_aaaa,
        0x5555_5555_5555_5555,
        0x8000_0000_0000_0001,
    ] {
        c.example(Boundary, input(x), Upstream)?;
    }
    c.seeded(|sample| vec![sample.bytes(0, 8)])
}

fn cases(id: &str, c: &mut Cases) -> Result<()> {
    match id {
        "field-k.inv" => return inv_cases(c),
        "field-k.square" => return square_cases(c),
        "field-k.add" => {
            c.example(Boundary, pair(0, 0), Upstream)?;
            c.example(
                Negative,
                pair(1, 1),
                Forbidden(2_u64.to_le_bytes().to_vec()),
            )?;
            c.example(Boundary, pair(1 << 63, 1), Upstream)?;
            c.example(Boundary, pair(u64::MAX, u64::MAX), Upstream)?;
            c.example(
                Positive,
                pair(0xaaaaaaaaaaaaaaaa, 0x5555555555555555),
                Upstream,
            )?;
            c.example(Positive, pair(0x123456789abcdef, u64::MAX), Upstream)?;
            c.example(Positive, pair(0x100000000, 0xffffffff), Upstream)?;
        }
        "field-k.mul" => {
            c.example(Positive, pair(3, 3), Upstream)?;
            c.example(
                Negative,
                pair(1 << 63, 2),
                Forbidden(0_u64.to_le_bytes().to_vec()),
            )?;
            c.example(Boundary, pair(u64::MAX, 0), Upstream)?;
            upstream(c)?;
        }
        _ => bail!("unknown operation {id}"),
    }
    let basis: Vec<u64> = (0..64).map(|bit| 1 << bit).collect();
    let corners = [0, 1, u64::MAX, 1 << 63, 0xf000000000000000, 0x1b];
    for words in [basis.as_slice(), &corners] {
        for &x in words {
            for &y in words {
                c.example(Generated, pair(x, y), Upstream)?;
            }
        }
    }
    c.seeded(|sample| vec![sample.bytes(0, 8), sample.bytes(1, 8)])
}
