#!/usr/bin/env bash
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
vm="$work/leanVM"
git init -q "$vm"
git -C "$vm" fetch --depth=1 https://github.com/leanEthereum/leanVM.git "$(jq -er .upstream.commit catalogue.json)"
git -C "$vm" checkout -q --detach FETCH_HEAD
python3 .github/scripts/catalogue.py --upstream "$vm"
"$vm/formal/lean_vm/scripts/export-verifier-fixtures-rust.sh" "$work/cases"
node tests/vectors.mjs "$vm" "$work/cases" "$@"
