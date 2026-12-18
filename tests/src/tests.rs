use super::*;
use serde_json::json;
use wasm::digest;

const PROVIDER: &str = r#"(module (import "env" "memory" (memory 65536 65536))
(func (export "load") (param i32) (result i32) local.get 0 i32.load8_u))"#;
const ENTRY: &str = r#"(module (import "env" "memory" (memory 65536 65536))
(import "provider" "load" (func $load (param i32) (result i32)))
(func (export "verify_execution") (param i32 i32 i32 i32 i32 i32 i32 i32 i32 i32) (result i32)
(local $last i32)
local.get 8 local.get 9 i32.add i32.const 1 i32.sub local.set $last
local.get $last i32.const -1 i32.ne if unreachable end
local.get $last local.get 0 i32.load8_u i32.store8
local.get 6 local.get $last call $load i32.store8 i32.const 1))"#;

fn graph() -> BTreeMap<String, Vec<String>> {
    BTreeMap::from([
        ("verifier".into(), vec!["provider".into()]),
        ("provider".into(), vec![]),
    ])
}
fn linked(entry: &str) -> Result<Candidate> {
    Candidate::load("verifier", &graph(), |id| {
        Ok(wat::parse_str(if id == "verifier" {
            entry
        } else {
            PROVIDER
        })?)
    })
}

#[test]
fn shared_last_byte_and_input_preservation() -> Result<()> {
    let inputs = vec![vec![42], vec![0; 32], vec![1]];
    let (output, used) =
        linked(ENTRY)?.call("verify_execution", &inputs, Some((abi::Effects::ABI, 1)))?;
    assert_eq!(output, [42]);
    assert!(used > 0);
    let write = ENTRY.replace(
        "local.get 6",
        "local.get 0 i32.const 8 i32.store8 local.get 6",
    );
    assert!(
        linked(&write)?
            .call("verify_execution", &inputs, Some((abi::Effects::ABI, 1)))
            .is_err()
    );
    Ok(())
}

#[test]
fn rejects_invalid_abi_and_unknown_imports() {
    for bad in [
        ENTRY.replace("65536 65536", "1 65536"),
        ENTRY.replace("provider", "other"),
        ENTRY.replace("local.get 8", "i32.const 1 memory.grow drop local.get 8"),
        "(module (memory 1))".into(),
        "(module (func) (start 0))".into(),
    ] {
        assert!(linked(&bad).is_err());
    }
    assert!(
        Candidate::load("verifier", &graph(), |id| {
            ensure!(id == "verifier");
            Ok(wat::parse_str(ENTRY)?)
        })
        .is_err()
    );
}

#[test]
fn scalar_signatures_exports_and_traps() -> Result<()> {
    let candidate = Candidate::load("provider", &graph(), |_| {
        Ok(wat::parse_str(
            r#"(module (func (export "id") (param i64) (result i64) local.get 0)
        (func (export "fail") (result i64) unreachable))"#,
        )?)
    })?;
    let input = u64::MAX.to_le_bytes().to_vec();
    let call = || candidate.call("id", std::slice::from_ref(&input), None);
    let (output, used) = call()?;
    assert_eq!(output, input);
    assert!(used > 0);
    assert_eq!(call()?.1, used);
    assert!(candidate.call("id", &[], None).is_err());
    assert!(candidate.call("fail", &[], None).is_err());
    assert!(candidate.validate_exports(&["id"].into(), true).is_err());
    assert!(!candidate.has("other"));
    Ok(())
}

#[test]
fn exact_replay_and_import_bindings() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path();
    fs::create_dir(dir.join("verifier"))?;
    let artifact = |name: &str, wat: &str| -> Result<serde_json::Value> {
        let bytes = wat::parse_str(wat)?;
        let file = format!("verifier/{name}.wasm");
        fs::write(dir.join(&file), &bytes)?;
        Ok(
            json!({"name":name,"file":file,"source":format!("targets/{name}/input.wat"),"sha256":digest(&bytes)}),
        )
    };
    let dep = artifact("provider", PROVIDER)?;
    let own = artifact("verifier", ENTRY)?;
    let sha = std::process::Command::new("git")
        .args(["rev-parse", "HEAD"])
        .output()?
        .stdout;
    let mut doc = json!({"revision":std::str::from_utf8(&sha)?.trim(),"schema_version":2,
      "targets":{"verifier":{"milestones":[{"id":"verifier.execution","status":"proved","artifacts":["verifier","provider"]}],
      "artifacts":[own,dep]},"provider":{"artifacts":[dep],"milestones":[]}}});
    let read = |data: &serde_json::Value| -> Result<Option<Candidate>> {
        fs::write(dir.join("manifest.json"), serde_json::to_vec(data)?)?;
        Replay::read(dir)?.candidate(dir, "verifier", &graph())
    };
    assert!(read(&doc)?.is_some());
    for pointer in [
        "/revision",
        "/targets/provider/artifacts/0/sha256",
        "/targets/verifier/milestones/0/artifacts/1",
    ] {
        let mut bad = doc.clone();
        *bad.pointer_mut(pointer).unwrap() = json!("wrong");
        assert!(read(&bad).is_err());
    }
    doc["targets"]["verifier"]["artifacts"] = json!([own]);
    assert!(read(&doc).is_err());
    fs::write(dir.join("verifier/provider.wasm"), b"changed")?;
    doc["targets"]["verifier"]["artifacts"] = json!([own, dep]);
    assert!(read(&doc).is_err());
    Ok(())
}

#[test]
fn raw_abi_status_and_memory() -> Result<()> {
    let module = |body: &str| {
        let wat = format!(
            r#"(module (import "env" "memory" (memory 65536 65536))
            (func (export "probe") (param i32 i32 i32 i32 i32 i32) (result i32) {body}))"#
        );
        Candidate::load("provider", &graph(), |_| Ok(wat::parse_str(&wat)?))
    };
    let regions = [[u32::MAX - 7, 24], [16, 8], [32, 0]];
    let correct = module("local.get 0 i32.const -8 i32.ne if unreachable end i32.const -2")?;
    correct.check_error("probe", &regions, -2)?;
    for (body, message) in [
        ("i32.const -1", "got -1"),
        ("i32.const 0", "got 0"),
        ("unreachable", "unreachable"),
        (
            "i32.const -1 i32.const 0 i32.store8 i32.const -2",
            "byte 4294967295",
        ),
        (
            "i32.const 999999 i32.const 7 i32.store8 i32.const -2",
            "byte 999999",
        ),
    ] {
        let err = module(body)?
            .check_error("probe", &regions, -2)
            .unwrap_err();
        assert!(format!("{err:#}").contains(message), "{err:#}");
    }
    let short = module("i32.const -1")?;
    short.check_error("probe", &[[0, 24], [24, 8], [32, 0]], -1)?;
    assert!(
        short
            .call("probe", &[vec![1; 24]], Some((abi::Effects::ABI, 1)))
            .is_err()
    );
    Ok(())
}

#[test]
fn pinned_component_access() {
    use components::{
        Digest,
        reference::{Transcript, keccak_f},
    };
    let mut lanes = [0; 25];
    keccak_f(&mut lanes);
    assert_eq!(lanes[0], 0xf1258f7940e1dde7);
    let mut cursor = Transcript::new(&[0; 24], Digest([0; 32]), Digest([0; 32]), true);
    assert!(cursor.next_scalar().is_ok());
    assert_eq!(cursor.scalars_read(), 1);
    assert!(cursor.next_scalar().is_err());
}

#[test]
fn success_memory_guarantees() -> Result<()> {
    use abi::{Effects, OnError, Output, Scratch};
    let strict = Effects {
        output: Output::ReturnedLength,
        scratch: Scratch::Preserve,
        on_error: OnError::Preserve,
    };
    let flexible = Effects {
        output: Output::Capacity,
        scratch: Scratch::Writable,
        ..strict
    };
    let make = |extra: &str| {
        let wat = format!(
            r#"(module (import "env" "memory" (memory 65536 65536))
            (func (export "copy") (param i32 i32 i32 i32 i32 i32) (result i32)
                local.get 2 local.get 0 i64.load i64.store {extra} i32.const 8))"#
        );
        Candidate::load("provider", &graph(), |_| Ok(wat::parse_str(&wat)?))
    };
    let probe = abi::Probe {
        inputs: vec![vec![42; 8]],
        output: 8,
        scratch: 0,
    };
    let layouts = probe.layouts(8)?;
    let check = |candidate: &Candidate, layout: &abi::Layout, policy| {
        candidate.check_layout(
            "copy",
            &layout.regions,
            layout.expected,
            &probe.inputs,
            &probe.inputs[0],
            Some(policy),
        )
    };
    let clean = make("")?;
    for layout in layouts.iter().filter(|l| l.expected >= 0) {
        check(&clean, layout, strict)?;
    }
    let padded = layouts.iter().find(|l| l.name == "spare-capacity").unwrap();
    for extra in [
        "local.get 4 i32.const 0 i32.store8",
        "local.get 2 i32.const 0 i32.store8 offset=8",
    ] {
        let dirty = make(extra)?;
        check(&dirty, padded, flexible)?;
        assert!(
            check(&dirty, padded, strict)
                .unwrap_err()
                .to_string()
                .contains("outside permitted")
        );
        assert!(
            dirty
                .call("copy", &probe.inputs, Some((strict, 8)))
                .is_err()
        );
    }
    for extra in [
        "i32.const 999999 i32.const 42 i32.store8",
        "local.get 0 i32.const 0 i32.store8",
        "local.get 2 i32.const 1 i32.sub i32.const 0 i32.store8",
    ] {
        assert!(check(&make(extra)?, padded, flexible).is_err());
    }
    Ok(())
}
