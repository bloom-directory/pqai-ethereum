# Execution verifier conformance

A case is one upstream directory containing `bytecode.bin` (little-endian u64 words), `public_input.bin` (32 bytes) and `proof.bin`. Pass every case by matching the pinned Rust `Bytecode::new` and checked `verify_execution` result byte for byte, including rejection category or the entire summary. Traps, resource failures and oracle crashes fail the run. The suite covers the fixed upstream guests and mutations of all three inputs.

From the repository root with Git, Node.js, Cargo and Rust installed, run

```sh
work=$(mktemp -d)
vm="$work/leanVM"
git init -q "$vm"
git -C "$vm" fetch --depth=1 https://github.com/leanEthereum/leanVM.git "$(node -p 'require("./catalogue.json").upstream.commit')"
git -C "$vm" checkout -q --detach FETCH_HEAD
"$vm/formal/lean_vm/scripts/export-verifier-fixtures-rust.sh" "$work/cases"
node tests/vectors.mjs "$vm" "$work/cases"
```

The last command checks the reference only. Append a candidate `verifier.wasm` path to test Wasm. Set `LEAN_VERIFY` to the pinned build of `leanvm-verify` to compare Lean verdicts too. Use the exporter's `--corpus` flag with a fresh output directory for broader coverage. Keep generated files outside the repo.

## Wasm test interface

Import one fixed wasm32 memory as `env.memory`. Export `verify_execution` taking five ordered pairs of i32 byte offsets and lengths for program, public input, proof, output and scratch. Return an i32 output length or -1 for insufficient resources. The runner supplies fresh 64 MiB memory per call, reserves 8 MiB for output and gives the remaining space after the inputs to scratch. These are test budgets. A production scope must specify supported sizes.

Treat offsets and lengths as unsigned, check bounds with widened arithmetic before access, and require disjoint regions aligned to eight bytes. Read only the supplied inputs and write only output and scratch. Keep field elements in little-endian coefficient order. Internal modules may share this memory. Pure scalar exports need no memory.

[oracle.rs](oracle.rs) defines the comparison encoding. Integers are little-endian, counts and offsets are u32, vectors are count-prefixed, and E is three u64 limbs.

- Byte 1 followed by the Rust error variant in UTF-8 indicates rejection, including its layer index when present. Framing errors use `BytecodeLength` or `PublicInputLength`.
- Byte 0 precedes log memory, table rows (vector of u64), log inverse rate, bytecode point (vector of E), Keccak scalar start and exclusive end, scalars (vector of E) and openings (vector of path vectors). Each path contains the u64 leaf index, leaf words (vector of u64) and siblings (vector of 32-byte digests).

A matching run is compatibility evidence. Proof acceptance still requires the registered Rocq theorem for the assembled bytes.
