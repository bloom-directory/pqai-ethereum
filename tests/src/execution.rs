use crate::{
    Options, VM,
    cases::{Inputs, compare},
    wasm::Candidate,
};
use anyhow::{Context, Result, ensure};
use std::{env, fs, io, path::Path, process::Command};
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
    if !program.len().is_multiple_of(8) {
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

const FILES: [&str; 3] = ["bytecode.bin", "public_input.bin", "proof.bin"];

fn check(
    opts: &Options,
    wasm: Option<&Candidate>,
    label: &str,
    inputs: &Inputs,
) -> Result<Vec<u8>> {
    ensure!(inputs.len() == 3);
    let result = verify(&inputs[0], &inputs[1], &inputs[2])
        .map(encode)
        .unwrap_or_else(|e| [b"\x01".as_slice(), e.as_bytes()].concat());
    if let Some(c) = wasm {
        compare(
            opts,
            label,
            c,
            "verify_execution",
            inputs,
            &result,
            Some(crate::abi::Effects::ABI),
        )?;
    }
    Ok(result)
}

// The upstream differential fuzzer invokes this executable as its Rust
// batch verifier. Compare the full Wasm summary before returning a verdict.
pub fn batch(opts: &Options, wasm: Option<&Candidate>) -> Result<()> {
    for line in io::stdin().lines() {
        let line = line?;
        let inputs = line.split('\t').map(fs::read).collect::<io::Result<_>>()?;
        let result = check(opts, wasm, &line, &inputs)?;
        if result[0] == 0 {
            println!("accept");
        } else {
            println!("reject {}", std::str::from_utf8(&result[1..])?);
        }
    }
    Ok(())
}

fn check_verdict(
    dir: &Path,
    label: &str,
    inputs: &Inputs,
    expected: bool,
    accepted: bool,
) -> Result<()> {
    if accepted == expected {
        return Ok(());
    }

    let verdict = |ok| if ok { "accept" } else { "reject" };
    let expected = verdict(expected);
    let actual = verdict(accepted);
    let report = serde_json::json!({"case": label, "expected": expected, "actual": actual});
    let mismatch = format!("unexpected Rust verdict {label}: expected {expected}, got {actual}");
    save_verdict(dir, inputs, &report)
        .with_context(|| format!("{mismatch}, could not save inputs to {}", dir.display()))?;
    anyhow::bail!("{mismatch}, see {}", dir.display())
}

fn save_verdict(dir: &Path, inputs: &Inputs, report: &serde_json::Value) -> Result<()> {
    fs::create_dir_all(dir)?;
    for (file, data) in FILES.iter().zip(inputs) {
        fs::write(dir.join(file), data)?;
    }
    fs::write(dir.join("verdict.json"), serde_json::to_vec(report)?)?;
    Ok(())
}

fn lean(exe: &Path, label: &str, inputs: &Inputs, accepted: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let mut cmd = Command::new(exe);
    for (file, data) in FILES.iter().zip(inputs) {
        let path = tmp.path().join(file);
        fs::write(&path, data)?;
        cmd.arg(path);
    }
    let run = cmd.env("LEAN_ABORT_ON_PANIC", "1").output()?;
    let message = if accepted {
        "verification succeeded"
    } else {
        "verification failed"
    };
    if run.status.code() != Some(i32::from(!accepted))
        || !String::from_utf8_lossy(&run.stdout)
            .trim()
            .ends_with(message)
        || String::from_utf8_lossy(&run.stderr).contains("PANIC")
    {
        let dir = Path::new("tests/target/failures");
        fs::create_dir_all(dir)?;
        for file in FILES {
            fs::copy(tmp.path().join(file), dir.join(file))?;
        }
        anyhow::bail!("Lean disagreement on {label}, expected {message}, observed {run:?}")
    }
    Ok(())
}

fn fuzz(exe: &Path, corpus: &Path) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let log = tmp.path().join("log");
    let args = serde_json::to_string(&env::args().skip(1).collect::<Vec<_>>())?;
    let status = Command::new("python3")
        .args(["-I", "-B"])
        .arg(format!(
            "{VM}/formal/Proofs/lean_vm/scripts/fuzz-verifier.py"
        ))
        .arg(corpus)
        .arg("--rust-exe")
        .arg(env::current_exe()?)
        .arg("--lean-exe")
        .arg(exe)
        .args([
            "--seed",
            "1",
            "--mutations",
            "250",
            "--keep",
            "tests/target/failures/fuzz",
            "--log",
        ])
        .arg(&log)
        .env("PQAI_BATCH_ARGS", args)
        .env("LEAN_ABORT_ON_PANIC", "1")
        .status()?;
    ensure!(status.success(), "upstream differential fuzzer failed");
    let results = fs::read_to_string(log)?;
    ensure!(!results.is_empty());
    for row in results.lines() {
        let fields: Vec<_> = row.split('\t').collect();
        ensure!(
            matches!(fields[4], "accept" | "reject") && fields[4] == fields[6],
            "fuzzer crash or disagreement {row}"
        );
    }
    Ok(())
}

pub fn run(opts: &Options, wasm: Option<&Candidate>) -> Result<()> {
    let lean_exe = env::var_os("LEAN_VERIFY").map(std::path::PathBuf::from);
    if opts.release {
        ensure!(
            lean_exe.is_some() && wasm.is_some() && opts.proved("verifier.execution"),
            "release requires LEAN_VERIFY and a replay with proved verifier.execution"
        );
        ensure!(
            opts.corpus.is_none(),
            "release must generate the full upstream corpus"
        )
    }
    let tmp = tempfile::tempdir()?;
    let corpus = opts.corpus.as_deref().unwrap_or(tmp.path());
    if opts.corpus.is_none() {
        let mut cmd = Command::new(format!(
            "{VM}/formal/Proofs/lean_vm/scripts/export-verifier-fixtures-rust.sh"
        ));
        cmd.env_remove("CARGO_TARGET_DIR").arg(corpus);
        if opts.extended {
            cmd.arg("--corpus");
        }
        ensure!(cmd.status()?.success(), "leanVM fixture export failed");
    }
    let mut dirs = fs::read_dir(corpus)?.collect::<io::Result<Vec<_>>>()?;
    dirs.sort_by_key(|d| d.file_name());
    let mut count = 0;
    for dir in dirs {
        if !dir.file_type()?.is_dir() {
            continue;
        }
        let path = dir.path();
        let [bc, public, proof] = FILES.map(|name| fs::read(path.join(name)));
        let inputs = vec![bc?, public?, proof?];
        ensure!(
            !inputs[0].is_empty() && inputs[1].len() == 32 && inputs[2].len() > 8,
            "bad fixture {path:?}"
        );
        let mut test = |name: &str, data: Inputs, verdict: Option<bool>| -> Result<()> {
            let label = format!("{}/{name}", dir.file_name().to_string_lossy());
            let result = check(opts, wasm, &label, &data).with_context(|| label.clone())?;
            let accepted = result[0] == 0;
            if let Some(expected) = verdict {
                check_verdict(
                    Path::new("tests/target/failures/rust"),
                    &label,
                    &data,
                    expected,
                    accepted,
                )?;
            }
            if let Some(exe) = &lean_exe {
                lean(exe, &label, &data, accepted)?;
            }
            count += 1;
            Ok(())
        };
        test("honest", inputs.clone(), Some(true))?;
        for kind in ["bytecode", "public", "scalar", "truncated", "extended"] {
            let mut data = inputs.clone();
            match kind {
                "bytecode" => {
                    data[0].remove(0);
                }
                "public" => data[1][0] ^= 1,
                "scalar" => data[2][8] ^= 1,
                "truncated" => {
                    data[2].pop();
                }
                _ => data[2].push(0),
            }
            test(kind, data, Some(false))?;
        }
        if opts.extended {
            for i in 0..16 {
                let mut data = inputs.clone();
                let pos = (i * 0x9e3779b9 + 7) % data[2].len();
                data[2][pos] ^= 1 << (i % 8);
                test(&format!("proof-bit-{i}"), data, None)?;
            }
        }
    }
    ensure!(count > 0, "empty execution suite");
    println!(
        "execution: {count} cases, Rust{}{}",
        if wasm.is_some() {
            " + Wasm"
        } else {
            " reference only"
        },
        if lean_exe.is_some() { " + Lean" } else { "" }
    );
    if opts.extended
        && let Some(exe) = lean_exe
    {
        fuzz(&exe, corpus)?;
    }
    Ok(())
}

#[test]
fn preserves_unexpected_verdict_inputs() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path().join("rust");
    let mut inputs = vec![vec![1; 8], vec![2; 32], vec![3; 9]];
    check_verdict(&dir, "guest/honest", &inputs, true, true)?;
    assert!(!dir.exists());

    for (label, accepted, expected, actual) in [
        ("guest/honest", false, "accept", "reject"),
        ("guest/public", true, "reject", "accept"),
    ] {
        let error = check_verdict(&dir, label, &inputs, !accepted, accepted).unwrap_err();
        assert!(error.to_string().contains(label));
        for (file, data) in FILES.iter().zip(&inputs) {
            assert_eq!(fs::read(dir.join(file))?, *data);
        }
        let report: serde_json::Value =
            serde_json::from_slice(&fs::read(dir.join("verdict.json"))?)?;
        assert_eq!(
            report,
            serde_json::json!({"case": label, "expected": expected, "actual": actual})
        );
        inputs[1][0] ^= 1;
    }
    Ok(())
}

#[test]
fn verdict_survives_write_failure() -> Result<()> {
    let file = tempfile::NamedTempFile::new()?;
    let inputs = vec![vec![1; 8], vec![2; 32], vec![3; 9]];
    let error = check_verdict(file.path(), "guest/honest", &inputs, true, false).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("guest/honest: expected accept, got reject")
    );
    assert!(error.downcast_ref::<io::Error>().is_some());
    Ok(())
}
