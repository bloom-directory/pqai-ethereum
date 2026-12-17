use crate::cases::{Adapter, Answer::*, Cases, Kind::*};
use anyhow::{Result, ensure};
use verifier::layout::{BUS_BITS, N_TABLES, OP_DEREF, OP_JUMP, OP_KECCAK, OP_MUL, OP_SET, OP_XOR};
use verifier::{
    MAX_LOG_BYTECODE, MAX_LOG_INV_RATE, MAX_LOG_MEMORY, MAX_STACKED_CLAIMS, MAX_STACKED_LOG,
    MAX_TABLE_LOG, MIN_LOG_INV_RATE, MIN_LOG_MEMORY, MIN_STACKED_LOG, TAG, whir_queries,
};

pub const ADAPTER: Adapter = Adapter { reference, cases };

// The verifier checks these limits at separate stages. This adapter
// exposes the individual predicates without constructing a layout.
fn reference(id: &str, args: &[Vec<u8>]) -> Result<Vec<u8>> {
    ensure!(id == "protocol.parameters" && args.len() == 1 && args[0].len() == 88);
    let mut fields = [0u64; 11];
    for (field, bytes) in fields.iter_mut().zip(args[0].chunks_exact(8)) {
        *field = u64::from_le_bytes(bytes.try_into()?);
    }
    let [mem, stack, rate, bytecode, claims, ..] = fields;
    let valid = [
        (MIN_LOG_MEMORY as u64..=MAX_LOG_MEMORY as u64).contains(&mem),
        (MIN_STACKED_LOG as u64..=MAX_STACKED_LOG as u64).contains(&stack),
        (MIN_LOG_INV_RATE as u64..=MAX_LOG_INV_RATE as u64).contains(&rate),
        bytecode <= MAX_LOG_BYTECODE as u64,
        claims <= MAX_STACKED_CLAIMS as u64,
    ];
    let order = [OP_XOR, OP_MUL, OP_SET, OP_DEREF, OP_JUMP, OP_KECCAK];
    ensure!(N_TABLES == order.len() && TAG.len() == 9);
    let mut out = [0u8; 32];
    out[..9].copy_from_slice(TAG);
    out[9] = BUS_BITS.try_into()?;
    out[10] = N_TABLES.try_into()?;
    out[11..16].copy_from_slice(&valid.map(u8::from));
    for (i, op) in order.into_iter().enumerate() {
        out[16 + i] = op.try_into()?;
        out[24 + i] = u8::from(fields[5 + i] <= MAX_TABLE_LOG as u64);
    }
    if valid[1] && valid[2] {
        ensure!(
            whir_queries(stack.try_into()?, rate.try_into()?).is_some(),
            "upstream query ladder missing for admitted stack and rate"
        );
    }
    Ok(out.to_vec())
}

fn input(fields: [u64; 11]) -> Vec<Vec<u8>> {
    vec![fields.into_iter().flat_map(u64::to_le_bytes).collect()]
}

fn cases(id: &str, c: &mut Cases) -> Result<()> {
    ensure!(id == "protocol.parameters");
    let low = [1, 16, 1, 0, 0, 0, 0, 0, 0, 0, 0];
    let high = [30, 30, 4, 30, 512, 30, 30, 30, 30, 30, 30];
    let good = [
        b"leanvm-v1".as_slice(),
        &[4, 6],
        &[1; 5],
        &[0, 1, 2, 3, 4, 5, 0, 0],
        &[1; 6],
        &[0; 2],
    ]
    .concat();
    c.example(Positive, input(low), Known(good.clone()))?;
    c.example(Boundary, input(high), Known(good.clone()))?;
    // Vary one field at a time to pin every flag position, including
    // all six tables. High bits must survive until the comparisons.
    for i in 0..11 {
        let mut words = low;
        for value in low[i]..=high[i] {
            words[i] = value;
            c.example(Generated, input(words), Known(good.clone()))?;
        }
        let mut bad = good.clone();
        bad[if i < 5 { 11 + i } else { 24 + i - 5 }] = 0;
        for value in low[i].checked_sub(1).into_iter().chain([
            high[i] + 1,
            (1 << 32) + low[i],
            (1 << 63) + low[i],
            u64::MAX,
        ]) {
            words[i] = value;
            c.example(Negative, input(words), Known(bad.clone()))?;
        }
    }
    for stack in 16..=30 {
        for rate in 1..=4 {
            let mut fields = high;
            fields[1] = stack;
            fields[2] = rate;
            c.example(Generated, input(fields), Known(good.clone()))?;
        }
    }
    let mut mixed = good.clone();
    mixed[11..16].fill(0);
    mixed[24..30].copy_from_slice(&[1, 0, 1, 0, 1, 0]);
    c.example(
        Negative,
        input([0, 15, 5, 31, 513, 0, 31, 30, 32, 1, u64::MAX]),
        Known(mixed),
    )?;
    c.probe(input(high), 32, 0)?;
    c.abi_error("short-record", [[0, 87], [88, 32], [120, 0]], -2);
    c.abi_error("long-record", [[0, 89], [96, 32], [128, 0]], -2);
    c.abi_error("invalid-before-short", [[0, 0], [0, 0], [0, 0]], -2);
    c.abi_error("unaligned-empty-scratch", [[0, 88], [88, 32], [121, 0]], -2);
    c.abi_error("overlap-before-short", [[0, 88], [80, 8], [88, 0]], -2);
    c.abi_error("empty-output-at-input", [[0, 88], [0, 0], [0, 0]], -1);
    c.abi_error("input-ends-at-4g", [[4294967208, 88], [0, 31], [32, 0]], -1);
    c.seeded(|sample| {
        if sample.0 % 4 == 0 {
            return vec![sample.bytes(0, 88)];
        }
        let bytes = sample.bytes(0, 22);
        input(std::array::from_fn(|i| {
            let x = u16::from_le_bytes([bytes[2 * i], bytes[2 * i + 1]]) as u64;
            match sample.0 % 4 {
                1 => low[i] + x % (high[i] - low[i] + 1),
                2 => x % (high[i] + 3),
                _ => [low[i], high[i], high[i] + 1, u64::MAX][(x % 4) as usize],
            }
        }))
    })
}
