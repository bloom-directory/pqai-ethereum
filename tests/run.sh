#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
vm=tests/target/leanVM
pin=$(python3 -c 'import json; print(json.load(open("catalogue.json"))["upstream"]["commit"])')
if [[ ! -d "$vm/.git" ]]; then git init -q "$vm"; fi
if [[ $(git -C "$vm" rev-parse --verify HEAD 2>/dev/null || true) != "$pin" ]]; then
    git -C "$vm" fetch --depth=1 https://github.com/leanEthereum/leanVM.git "$pin"
    git -C "$vm" checkout -q --detach "$pin"
fi
[[ $(git -C "$vm" rev-parse HEAD) == "$pin" && -z $(git -C "$vm" status --porcelain) ]] ||
    { echo "Expected clean upstream cache at $pin in $vm" >&2; exit 1; }
python3 -B tests/components/prepare.py
export CARGO_TARGET_DIR="$PWD/tests/target"
if [[ " $* " == *" --ci "* || " $* " == *" --release "* ]]; then
    python3 -B .github/scripts/catalogue.py --upstream "$vm"
    cargo test --locked --manifest-path tests/Cargo.toml
    rustc --edition=2024 -O --test "$vm/crates/verifier/src/lib.rs" -o tests/target/upstream-tests
    tests/target/upstream-tests
fi
cargo run --locked --manifest-path tests/Cargo.toml -- "$@"
