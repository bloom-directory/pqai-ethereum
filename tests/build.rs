// Only target scopes register adapters. No commands or module paths in the target manifest.
use std::{env, fs, path::PathBuf};

fn main() {
    let root = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap())
        .parent()
        .unwrap()
        .join("targets");
    println!("cargo:rerun-if-changed=../targets");
    let mut modules = String::new();
    let mut arms = String::new();
    let mut paths: Vec<_> = fs::read_dir(root)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    paths.sort();
    for (i, path) in paths
        .iter()
        .filter(|p| p.join("verify.conf").is_file())
        .enumerate()
    {
        let id = path.file_name().unwrap().to_str().unwrap();
        let file = path.join("adapter.rs");
        assert!(
            file.is_file() && !file.is_symlink(),
            "Missing adapter for {id}"
        );
        modules.push_str(&format!("#[path={file:?}] mod target{i};\n"));
        arms.push_str(&format!("{id:?} => target{i}::ADAPTER,\n"));
    }
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    fs::write(out.join("adapters.rs"), format!("{modules}
        fn adapter(name: &str) -> Adapter {{ match name {{ {arms} _ => panic!(\"no adapter for {{name}}\") }} }}")).unwrap();
}
