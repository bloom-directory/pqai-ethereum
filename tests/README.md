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

The reference workflow runs the Rust comparison. Recheck proofs also runs `bash tests/execution.sh --replay <bundle-directory>` on PRs and main as soon as the replayed verifier exports `verify_execution`. It checks the revision, digests and imported providers against their own replays. A proved `verifier.execution` requires the export and bindings for every loaded module. A mismatch blocks the check and publication of proof credit. Before the export exists, the candidate step is skipped. Set `LEAN_VERIFY` to the pinned `leanvm-verify` executable to compare Lean verdicts. For broader coverage run the exporter with `--corpus` and a fresh directory. Keep generated files outside the repo.

Supply a module exporting `verify_execution` to test Wasm. Append one `target-id=path.wasm` argument per imported provider, including transitive imports. Omit those arguments for a self-contained verifier.

```sh
node tests/vectors.mjs "$vm" "$work/cases" verifier.wasm
```

## Wasm ABI v1

- **Linking.** One module per target. Import functions under the provider's exact catalogue ID and exported function name. Only direct `requires` edges are allowed. Instantiate each provider once per invocation in dependency order. No host calls, imported globals, tables or start functions. Component scopes define the exact export names, parameter types and results. Keep published signatures stable.
- **Memory.** Every memory-using module imports the same non-threaded wasm32 `(import "env" "memory" (memory 65536 65536))`. The caller supplies one fixed 4 GiB memory. No private memory, growth or implicit allocator. Pure scalar functions such as `field-k.k_add` and `field-k.k_mul` use `(i64, i64) -> i64` without memory.
- **Buffers.** Pass read-only inputs first, then output and scratch. Each region is a pair of unsigned i32 byte offset and byte length. Require eight-byte aligned starts, disjoint regions and widened bounds checks before access. The exclusive end may equal 2^32. Offset zero is valid. A single length is at most 2^32 − 1. The caller owns all storage. Write only inside output and scratch, pass bounded subregions to callees and retain no pointers. Encode words little-endian and field limbs in ascending coefficient order.
- **Returns.** Buffer functions return a nonnegative i32 count of output bytes, -1 for insufficient resources or -2 for invalid regions. Protocol rejection is encoded in output. Both negative results and traps fail a conformance case.

The entry point `verify_execution` takes five pairs in order for program, public input, proof, output and scratch. The runner reserves 8 MiB for output and gives the remaining space after output to scratch. Inputs, output and workspace must fit together. Run `node --test tests/abi.test.mjs` with wasm-tools to check linking and access at address 0xffffffff. Runtime checks complement each component’s formal memory and import obligations.

## Execution result

[oracle.rs](oracle.rs) defines the comparison encoding. Integers are little-endian, counts and offsets are u32, vectors are count-prefixed, and E is three u64 limbs.

- Byte 1 followed by the Rust error variant in UTF-8 indicates rejection, including its layer index when present. Framing errors use `BytecodeLength` or `PublicInputLength`.
- Byte 0 precedes log memory, table rows (vector of u64), log inverse rate, bytecode point (vector of E), Keccak scalar start and exclusive end, scalars (vector of E) and openings (vector of path vectors). Each path contains the u64 leaf index, leaf words (vector of u64) and siblings (vector of 32-byte digests).

A matching run is compatibility evidence. Proof acceptance still requires the registered Rocq theorem for the assembled bytes.

## Composition regression

Run `python3 -B tests/composition/run.py` inside the pinned checker with the repository checked out and the opam environment active. The test creates a temporary registry. It first proves a consumer export with an absent provider. It then replays the provider, adds an import and a second export to the consumer and checks both consumer theorems on the changed bytes.

The Rocq statements check the parsed module shapes and a WasmCert execution returning 7 in a concrete linked store with the same memory address in both instances. They exercise proof reuse and reachability. Production contracts must additionally cover every permitted linking and every execution, including termination and memory effects.
