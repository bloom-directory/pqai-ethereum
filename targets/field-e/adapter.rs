// Upstream exposes E::to_bytes and reads E only inside its private proof
// transcript, as three little-endian u64 words in c0, c1, c2 order.
use crate::cases::{Adapter, Example};
use anyhow::{Result, bail, ensure};
use verifier::E;

pub const ADAPTER: Adapter = Adapter { reference, vectors };

fn reference(operation: &str, args: &[Vec<u8>]) -> Result<Vec<u8>> {
    ensure!(
        operation == "E::to_bytes",
        "unknown E operation {operation}"
    );
    ensure!(args.len() == 1 && args[0].len() == 24);
    let limb =
        |i: usize| -> Result<u64> { Ok(u64::from_le_bytes(args[0][8 * i..8 * i + 8].try_into()?)) };
    Ok(E::new(limb(0)?, limb(1)?, limb(2)?).to_bytes().to_vec())
}

fn vectors(operation: &str) -> Result<Vec<Example>> {
    bail!("upstream publishes no codec vectors for {operation}")
}
