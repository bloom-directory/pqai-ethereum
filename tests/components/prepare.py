"""Build the component reference from pinned blobs with only public re-exports."""
from pathlib import Path
import json
import subprocess

tests = Path(__file__).resolve().parents[1]
vm = tests / "target/leanVM"
out = tests / "target/components"
pin = json.loads((tests.parent / "catalogue.json").read_text())["upstream"]["commit"]
source = f"{pin}:crates/verifier/src"
exports = b"""
pub mod reference {
    pub use crate::hash::{Digest, keccak_f, keccak_hash};
    pub use crate::transcript::Transcript;
}
"""


def git(*args):
    return subprocess.check_output(["git", "-C", vm, *args])


out.mkdir(exist_ok=True)
for name in git("ls-tree", "--name-only", source).decode().splitlines():
    if not name.endswith(".rs") or Path(name).name != name:
        raise SystemExit(f"Review new upstream verifier source: {name}")
    data = git("show", f"{source}/{name}")
    if name == "lib.rs":
        data += exports
    path = out / name
    if path.is_symlink():
        raise SystemExit(f"Unexpected symlink: {path}")
    if not path.exists() or path.read_bytes() != data:
        path.write_bytes(data)
