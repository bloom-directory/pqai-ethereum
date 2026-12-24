use crate::cases::{Adapter, Answer::*, Cases, Kind::*};
use anyhow::{Context, Result, bail, ensure};
use std::fs;
use verifier::{
    MAX_LOG_INV_RATE, MAX_STACKED_LOG, MIN_LOG_INV_RATE, MIN_STACKED_LOG, VerifierError,
    derive_config, whir_queries,
};

pub const ADAPTER: Adapter = Adapter { reference, cases };
const CONTRACT: &str = "targets/whir/Contract.v";
const UPSTREAM: &str =
    "tests/target/leanVM/formal/Proofs/lean_vm/tests/LeanVMTests/Protocol/Verifier/Helpers.lean";

// Every answer comes from the pinned derive_config. The number of levels is
// followed by one byte each for the fold count, inverse rate log and query
// count of every level. Byte 1 alone is WhirShape.
fn reference(id: &str, args: &[Vec<u8>]) -> Result<Vec<u8>> {
    ensure!(id == "whir.config" && args.len() == 1 && args[0].len() == 16);
    let (stack, rate) = args[0].split_at(8);
    let stack = usize::try_from(u64::from_le_bytes(stack.try_into()?))?;
    let rate = usize::try_from(u64::from_le_bytes(rate.try_into()?))?;
    let queries = whir_queries(stack, rate);
    let config = match derive_config(stack, rate) {
        Ok(config) => config,
        Err(VerifierError::WhirShape) => {
            ensure!(queries.is_none(), "upstream rejects a tabulated pair");
            return Ok(vec![1]);
        }
        // The contract shows that no input reaches QueryCountLadder.
        Err(e) => bail!("unexpected upstream error: {e:?}"),
    };
    let levels = config.folds.len();
    ensure!(
        queries == Some(config.queries)
            && config.queries.len() == levels
            && config.log_inv_rates.len() == levels,
        "review the upstream WhirConfig"
    );
    let mut out = vec![levels.try_into()?];
    for level in 0..levels {
        for value in [
            config.folds[level],
            config.log_inv_rates[level],
            config.queries[level],
        ] {
            out.push(value.try_into()?);
        }
    }
    Ok(out)
}

// The runner starts in the repository root. A file that is missing at run
// time stops this milestone and no other target.
fn read(path: &str) -> Result<String> {
    fs::read_to_string(path).with_context(|| format!("cannot read {path}"))
}

// The contract repeats the table. Compare every entry with the pinned Rust,
// so a changed table cannot leave the contract behind unnoticed.
fn check_contract() -> Result<()> {
    let contract = read(CONTRACT)?;
    let (table, _) = contract
        .split_once("Definition query_table")
        .and_then(|(_, rest)| rest.split_once("%Z."))
        .with_context(|| format!("no query_table in {CONTRACT}"))?;
    let mut entries = table.split('[').filter_map(|part| part.split_once(']'));
    for rate in MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE {
        for stack in MIN_STACKED_LOG..=MAX_STACKED_LOG {
            let counts = whir_queries(stack, rate).unwrap_or_default();
            let counts: Vec<_> = counts.iter().map(usize::to_string).collect();
            let upstream = counts.join(";");
            let entry = entries.next().map_or("nothing", |(entry, _)| entry);
            ensure!(
                entry == upstream,
                "{CONTRACT} has {entry} for stack {stack}, rate {rate}, upstream has {upstream}"
            );
        }
    }
    ensure!(entries.next().is_none(), "{CONTRACT} has extra entries");
    Ok(())
}

// The pinned Lean tests list the folds, inverse rate logs and query counts
// of every admitted pair, one pair per line. Read them from that checkout.
fn upstream() -> Result<Vec<([u64; 2], Vec<u8>)>> {
    let source = read(UPSTREAM)?;
    let (_, table) = source
        .split_once("def refConfigs :")
        .context("review upstream refConfigs")?;
    let mut rows = vec![];
    for line in table.lines().skip(1).take_while(|line| !line.is_empty()) {
        let values = line
            .split(|c: char| !c.is_ascii_digit())
            .filter(|digits| !digits.is_empty())
            .map(str::parse)
            .collect::<Result<Vec<u8>, _>>()?;
        let [stack, rate, fields @ ..] = values.as_slice() else {
            bail!("review upstream refConfigs format")
        };
        let levels = fields.len() / 3;
        ensure!(
            fields.len() == 3 * levels,
            "review upstream refConfigs format"
        );
        let mut answer = vec![levels.try_into()?];
        for i in 0..levels {
            answer.extend([fields[i], fields[levels + i], fields[2 * levels + i]]);
        }
        rows.push(([*stack, *rate].map(u64::from), answer));
    }
    Ok(rows)
}

fn input(stack: u64, rate: u64) -> Vec<Vec<u8>> {
    vec![[stack.to_le_bytes(), rate.to_le_bytes()].concat()]
}

fn cases(id: &str, c: &mut Cases) -> Result<()> {
    ensure!(id == "whir.config");
    check_contract()?;
    let stacks = MIN_STACKED_LOG as u64..=MAX_STACKED_LOG as u64;
    let rates = MIN_LOG_INV_RATE as u64..=MAX_LOG_INV_RATE as u64;
    let rejected = || Known(vec![1]);
    // Two answers written by hand, as in the contract's examples. They pin the
    // byte layout and, over three and six levels, the ladder rule.
    let smallest = vec![3, 6, 1, 223, 4, 4, 56, 4, 7, 30];
    c.example(Positive, input(16, 1), Known(smallest.clone()))?;
    let largest = vec![
        6, 6, 4, 57, 4, 7, 33, 4, 10, 23, 4, 13, 18, 4, 16, 15, 4, 19, 12,
    ];
    c.example(Boundary, input(30, 4), Known(largest))?;
    // The rates that a domain reduction of 1 for every level, or none, would give.
    for wrong_rates in [[1, 6, 9], [1, 7, 11]] {
        let mut wrong = smallest.clone();
        for (level, rate) in wrong_rates.into_iter().enumerate() {
            wrong[2 + 3 * level] = rate;
        }
        c.example(Negative, input(16, 1), Forbidden(wrong))?;
    }
    let mut known = upstream()?.into_iter();
    for stack in stacks.clone() {
        for rate in rates.clone() {
            let (pair, answer) = known.next().context("upstream lists fewer pairs")?;
            ensure!(pair == [stack, rate], "review upstream refConfigs order");
            c.example(Generated, input(stack, rate), Known(answer))?;
            // An admitted low half must not hide the high half of either word.
            for high in [1 << 32, 1 << 63] {
                c.example(Negative, input(stack + high, rate), rejected())?;
                c.example(Negative, input(stack, rate + high), rejected())?;
            }
        }
    }
    ensure!(known.next().is_none(), "upstream lists more pairs");
    // The invalid neighbors form a ring around the 60 admitted pairs.
    let mut ring = 0;
    for stack in stacks.start() - 1..=stacks.end() + 1 {
        for rate in rates.start() - 1..=rates.end() + 1 {
            if !(stacks.contains(&stack) && rates.contains(&rate)) {
                c.example(Negative, input(stack, rate), rejected())?;
                ring += 1;
            }
        }
    }
    ensure!(ring == 17 * 6 - 60, "review the admitted window");
    for (stack, rate) in [(0, 0), (1, 16), (u64::MAX, 1), (16, u64::MAX)] {
        c.example(Boundary, input(stack, rate), rejected())?;
    }
    // Flip every bit of either word at the corners of the window.
    for stack in [16, 30] {
        for rate in [1, 4] {
            for bit in 0..64 {
                c.example(Generated, input(stack ^ (1 << bit), rate), Upstream)?;
                c.example(Generated, input(stack, rate ^ (1 << bit)), Upstream)?;
            }
        }
    }
    // Three levels leave part of the minimum capacity unused, so the layouts
    // also catch writes after the last level.
    c.probe(input(16, 1), 19, 0)?;
    // Each case with -2 breaks exactly one rule. Where possible the output is
    // also too short, because every rule comes before the capacity.
    for length in [0, 8, 15, 17, 24, 272] {
        let regions = [[0, length], [272, 18], [296, 0]];
        c.abi_error(&format!("input-length-{length}"), regions, -2);
    }
    // The runner shifts each start by one byte. A start off by two or four is
    // wrong as well, also for an empty region.
    for region in 0..3 {
        for shift in [2, 4] {
            let mut regions = [[0, 16], [24, 0], [48, 0]];
            regions[region][0] += shift;
            c.abi_error(&format!("region-{region}-off-by-{shift}"), regions, -2);
        }
    }
    // The same rule for two regions at once. Two starts that are off by four add
    // up to a multiple of eight.
    for (i, j) in [(0, 1), (0, 2), (1, 2)] {
        let mut regions = [[0, 16], [24, 0], [48, 0]];
        regions[i][0] += 4;
        regions[j][0] += 4;
        c.abi_error(&format!("regions-{i}-{j}-off-by-4"), regions, -2);
    }
    c.abi_error("input-past-4g", [[4294967288, 16], [0, 0], [0, 0]], -2);
    c.abi_error("output-past-4g", [[0, 16], [4294967288, 16], [16, 0]], -2);
    c.abi_error("scratch-past-4g", [[0, 16], [16, 0], [24, 4294967280]], -2);
    c.abi_error("output-1-past-4g", [[0, 16], [4294967288, 9], [0, 0]], -2);
    // The first 19 output bytes end below 4 GiB. The declared capacity does not.
    c.abi_error(
        "spare-capacity-past-4g",
        [[0, 16], [16, 4294967288], [0, 0]],
        -2,
    );
    // The runner only starts a later region inside an earlier one. Here two
    // regions start together, or the later one begins below the other and runs
    // over it up to 2^32, which is zero in 32 bits.
    c.abi_error("output-at-input", [[0, 16], [0, 8], [16, 0]], -2);
    c.abi_error("scratch-at-input", [[0, 16], [16, 8], [0, 8]], -2);
    c.abi_error("scratch-at-output", [[0, 16], [16, 8], [16, 8]], -2);
    c.abi_error(
        "output-over-input",
        [[2147483648, 16], [8, 4294967288], [0, 0]],
        -2,
    );
    c.abi_error(
        "scratch-over-input",
        [[2147483648, 16], [0, 8], [8, 4294967288]],
        -2,
    );
    c.abi_error(
        "scratch-over-output",
        [[0, 16], [2147483648, 16], [16, 4294967280]],
        -2,
    );
    // A small region can lie strictly inside another one. A check of the first
    // and last byte of the outer region alone misses it.
    c.abi_error("output-inside-input", [[0, 16], [8, 4], [0, 0]], -2);
    c.abi_error("scratch-inside-input", [[0, 16], [0, 0], [8, 4]], -2);
    c.abi_error("scratch-inside-output", [[0, 16], [16, 18], [24, 4]], -2);
    for (i, j) in [(0, 1), (0, 2), (1, 2)] {
        let mut overlap = |first: [u32; 2], [start, length]: [u32; 2], other: u32| {
            let mut regions = [[other, 16], [other, 0], [other, 0]];
            regions[i] = first;
            regions[j] = [start, length];
            c.abi_error(&format!("overlap-{i}-{j}-{start}-{length}"), regions, -2);
        };
        // The second region starts before, with or after the first, and ends
        // before, with or after it, each time with the smallest length.
        for (start, lengths) in [(0, [9, 24, 25]), (8, [1, 16, 17]), (16, [1, 8, 9])] {
            for length in lengths {
                overlap([8, 16], [start, length], 40);
            }
        }
        // Addresses above 2^31 are negative as signed numbers, and an end of
        // 2^32 is zero in 32 bits.
        overlap([2147483672, 16], [2147483664, 16], 0);
        overlap([4294967280, 16], [4294967288, 1], 0);
    }
    // Output and scratch share one byte: the last of nine, or the only one.
    c.abi_error("scratch-at-last-byte", [[16, 16], [0, 9], [8, 1]], -2);
    c.abi_error("one-byte-output", [[16, 16], [0, 1], [0, 8]], -2);
    // These regions are valid. The filler they hold is no admitted pair, and
    // even its one-byte rejection needs the full capacity.
    c.abi_error("rejection-needs-capacity", [[0, 16], [16, 18], [40, 8]], -1);
    c.abi_error("empty-output-at-input", [[0, 16], [0, 0], [0, 0]], -1);
    c.abi_error("empty-output-in-input", [[0, 16], [8, 0], [16, 0]], -1);
    c.abi_error("empty-output-in-scratch", [[0, 16], [24, 0], [16, 16]], -1);
    c.abi_error("empty-scratch-in-input", [[0, 16], [16, 18], [8, 0]], -1);
    c.abi_error("empty-scratch-in-output", [[0, 16], [16, 18], [24, 0]], -1);
    // Ordinary calls lay the regions out in order. These touch in other orders.
    c.abi_error("scratch-output-input", [[32, 16], [16, 16], [0, 16]], -1);
    c.abi_error("input-scratch-output", [[0, 16], [24, 18], [16, 8]], -1);
    c.abi_error("scratch-input-output", [[16, 16], [32, 18], [0, 16]], -1);
    // Valid regions high in memory: an end of 2^32, two orders above 2^31, and
    // a scratch longer than 2^31.
    c.abi_error("input-ends-at-4g", [[4294967280, 16], [0, 18], [24, 0]], -1);
    c.abi_error(
        "high-output-input-scratch",
        [[2147483672, 16], [2147483648, 1], [2147483688, 1]],
        -1,
    );
    c.abi_error(
        "high-scratch-input-output",
        [[2147483672, 16], [2147483688, 1], [2147483648, 1]],
        -1,
    );
    c.abi_error(
        "long-scratch",
        [[2147483688, 16], [2147483672, 1], [0, 2147483656]],
        -1,
    );
    c.seeded(|sample| {
        let bytes = sample.bytes(0, 16);
        let word = |i: usize| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap());
        let stack = stacks.start() + word(0) % 15;
        let rate = rates.start() + word(1) % 4;
        match sample.0 % 4 {
            0 => vec![bytes],
            1 => input(stack, rate),
            2 => input(word(0) % 48, word(1) % 8),
            _ => input(word(0) << 32 | stack, rate),
        }
    })
}
