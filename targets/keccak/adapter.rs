use crate::cases::{Adapter, Answer::*, Cases, Kind::*};
use anyhow::{Result, ensure};
use components::reference::keccak_f;

pub const ADAPTER: Adapter = Adapter { reference, cases };
const BYTES: usize = 25 * 8;

fn encode(lanes: [u64; 25]) -> Vec<u8> {
    lanes.into_iter().flat_map(u64::to_le_bytes).collect()
}

fn reference(operation: &str, args: &[Vec<u8>]) -> Result<Vec<u8>> {
    ensure!(operation == "keccak.permute");
    ensure!(args.len() == 1 && args[0].len() == BYTES);
    let mut lanes = [0; 25];
    for (lane, bytes) in lanes.iter_mut().zip(args[0].chunks_exact(8)) {
        *lane = u64::from_le_bytes(bytes.try_into()?);
    }
    keccak_f(&mut lanes);
    Ok(encode(lanes))
}

// Keccak-f[1600] on the all-zero state in lane order x + 5*y.
const ZERO_OUTPUT: [u64; 25] = [
    0xf125_8f79_40e1_dde7,
    0x84d5_ccf9_33c0_478a,
    0xd598_261e_a65a_a9ee,
    0xbd15_4730_6f80_494d,
    0x8b28_4e05_6253_d057,
    0xff97_a42d_7f8e_6fd4,
    0x90fe_e5a0_a446_47c4,
    0x8c5b_da0c_d619_2e76,
    0xad30_a6f7_1b19_059c,
    0x3093_5ab7_d08f_fc64,
    0xeb5a_a93f_2317_d635,
    0xa9a6_e626_0d71_2103,
    0x81a5_7c16_dbcf_555f,
    0x43b8_31cd_0347_c826,
    0x01f2_2f1a_11a5_569f,
    0x05e5_635a_21d9_ae61,
    0x64be_fef2_8cc9_70f2,
    0x6136_7095_7bc4_6611,
    0xb87c_5a55_4fd0_0ecb,
    0x8c3e_e88a_1ccf_32c8,
    0x940c_7922_ae3a_2614,
    0x1841_f924_a2c5_09e4,
    0x16f5_3526_e704_65c2,
    0x75f6_44e9_7f30_a13b,
    0xeaf1_ff7b_5cec_a249,
];

fn cases(id: &str, c: &mut Cases) -> Result<()> {
    ensure!(id == "keccak.permute");
    let zero = vec![0; BYTES];
    c.example(Boundary, vec![zero.clone()], Known(encode(ZERO_OUTPUT)))?;
    c.example(Boundary, vec![vec![0xff; BYTES]], Upstream)?;
    let ascending: Vec<u8> = (0..200).collect();
    c.example(Positive, vec![ascending.clone()], Upstream)?;
    c.example(
        Negative,
        vec![ascending.clone()],
        Forbidden(ascending.clone()),
    )?;
    // Catch a transposed output and big-endian lane encoding.
    let transposed = std::array::from_fn(|i| ZERO_OUTPUT[5 * (i % 5) + i / 5]);
    for wrong in [transposed, ZERO_OUTPUT.map(u64::swap_bytes)] {
        c.example(Negative, vec![zero.clone()], Forbidden(encode(wrong)))?;
    }
    for bit in 0..BYTES * 8 {
        let mut bytes = vec![0; BYTES];
        bytes[bit / 8] = 1 << (bit % 8);
        c.example(Generated, vec![bytes], Upstream)?;
    }

    c.probe(vec![ascending], 200, 0)?;
    c.abi_error("short-input", [[0, 199], [200, 200], [400, 0]], -2);
    c.abi_error("long-input", [[0, 201], [208, 200], [408, 0]], -2);
    c.abi_error("empty-output-at-input", [[0, 200], [0, 0], [8, 0]], -1);
    c.abi_error(
        "input-ends-at-4g",
        [[4294967096, 200], [0, 199], [0, 0]],
        -1,
    );
    c.abi_error(
        "unaligned-empty-scratch",
        [[0, 200], [200, 200], [401, 0]],
        -2,
    );
    c.abi_error(
        "overlap-before-short-output",
        [[0, 200], [192, 8], [200, 0]],
        -2,
    );
    c.abi_error(
        "overlap-in-output-tail",
        [[0, 200], [200, 208], [400, 8]],
        -2,
    );
    c.seeded(|sample| vec![sample.bytes(0, BYTES)])
}
