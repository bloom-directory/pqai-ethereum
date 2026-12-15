// Compiled directly against the pinned, std-only verifier crate.
use std::{
    env, fs,
    io::{self, Write},
};
use verifier::{Bytecode, Summary};

fn count(out: &mut Vec<u8>, n: usize) {
    out.extend(u32::try_from(n).unwrap().to_le_bytes());
}

fn encode(s: Summary) -> Vec<u8> {
    let mut out = vec![0];
    count(&mut out, s.log_memory);
    count(&mut out, s.table_rows.len());
    for row in s.table_rows {
        out.extend(row.to_le_bytes());
    }
    count(&mut out, s.log_inv_rate);
    count(&mut out, s.bytecode_point.len());
    for e in s.bytecode_point {
        out.extend(e.to_bytes());
    }
    count(&mut out, s.keccak_scalars.start);
    count(&mut out, s.keccak_scalars.end);
    count(&mut out, s.read.scalars.len());
    for e in s.read.scalars {
        out.extend(e.to_bytes());
    }
    count(&mut out, s.read.openings.len());
    for paths in s.read.openings {
        count(&mut out, paths.len());
        for path in paths {
            out.extend(path.leaf_index.to_le_bytes());
            count(&mut out, path.leaf.len());
            for word in path.leaf {
                out.extend(word.to_bytes());
            }
            count(&mut out, path.siblings.len());
            for digest in path.siblings {
                out.extend(digest);
            }
        }
    }
    out
}

fn verify(program: &[u8], public: &[u8], proof: &[u8]) -> Result<Summary, String> {
    if program.len() % 8 != 0 {
        return Err("BytecodeLength".into());
    }
    let words: Vec<u64> = program
        .chunks_exact(8)
        .map(|word| u64::from_le_bytes(word.try_into().unwrap()))
        .collect();
    let public = public.try_into().map_err(|_| "PublicInputLength")?;
    Bytecode::new(&words)
        .and_then(|bc| verifier::verify_execution(&bc, public, proof))
        .map_err(|error| format!("{error:?}"))
}

fn main() {
    let paths: Vec<_> = env::args_os()
        .skip(1)
        .map(|p| fs::read(p).unwrap())
        .collect();
    let result = verify(&paths[0], &paths[1], &paths[2])
        .map(encode)
        .unwrap_or_else(|e| [b"\x01".as_slice(), e.as_bytes()].concat());
    io::stdout().write_all(&result).unwrap();
}
