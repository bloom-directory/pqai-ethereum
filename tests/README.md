# Differential tests

Run from the repository root on a 64-bit host with Git, Bash, Python 3.11+ and current stable Rust with Cargo. The first run fetches the exact [catalogue](../catalogue.json) revision into the ignored `tests/target/leanVM` cache. The harness links its std-only verifier crate directly. A dirty upstream checkout stops the run.

```sh
./ltp test field-k.add
./ltp test field-k
./ltp test --all
./ltp test --all --extended
```

A missing implementation prints **reference only**. This checks reference inputs and known answers and earns no credit. With a module present, a named milestone requires its export. A target run checks all available registered exports. CI requires every proved export and rejects unknown exports. Check the output to see which operations actually ran Wasm.

Local runs assemble the working WAT. Pass `--module verifier=verifier.wasm` and repeat `--module target-id=path.wasm` for imported providers to test specific binaries. Use `--cases DIR` to reuse exported execution fixtures. In CI, `--replay DIR` consumes the exact bundle produced by the proof checker, checking revision, hashes and provider identity. Module overrides cannot be combined with replay. Wasm traps, fuel exhaustion and output discrepancies fail the suite. The harness writes failing Wasm comparisons to `tests/target/failures/counterexample.json` with inputs as byte arrays, expected and actual output, upstream pin and module hashes.

## Coverage

| Run | Components | Execution verifier |
| --- | --- | --- |
| Local | Examples, selected deterministic families and up to 128 seeded inputs | `--all` or `verifier` runs the fixed upstream guests and five mutations per guest |
| PR and main | `--ci` runs each scope's full sample budget, harness regressions and upstream verifier unit tests | Same fixed corpus, full byte comparison when the entry point is available |
| Nightly | `--extended` runs ten times each sample budget | Upstream `--corpus` and additional proof bit flips |
| Release | All catalogue proofs required on the replay revision | Extended corpus plus Lean verdict comparison and upstream structured differential fuzzing |

The execution inputs are `bytecode.bin` (little-endian u64 words), `public_input.bin` (32 bytes) and `proof.bin` from leanVM's `formal/Proofs/lean_vm/scripts/export-verifier-fixtures-rust.sh`. Each case compares program preparation and checked `verify_execution` through the full summary or rejection category. Lean compares acceptance only.

To include Lean, build `lake build leanvm-verify` in the pinned checkout's `formal/Proofs/lean_vm` and set `LEAN_VERIFY` to the absolute path of `.lake/build/bin/leanvm-verify`. Extended runs with Lean use upstream `scripts/fuzz-verifier.py` with seed 1 and 250 cases per fixture. Its batch interface sends the same structured and random mutations through the Rust harness and any linked Wasm candidate. Crashes and missing verdicts fail. For release, download the proof replay bundle from a successful full replay at HEAD and run

```sh
LEAN_VERIFY=/absolute/path/to/leanvm-verify ./ltp test --all --release --replay /path/to/proof-replay-bundle
```

## Registering a scope

Keep replay paths and artifact names in `verify.conf`. In [target.toml](../targets/field-k/target.toml), set `schema = 1` and list `[[milestones]]` in contract order. Each entry names its ID, statement, theorem, ordered prerequisites and optional artifact subset. Its `[milestones.export]` declares a unique Wasm name, ABI (`i64` or `buffers`) and input count excluding output and scratch.

Supply a reviewed `adapter.rs` with an `ADAPTER` containing two functions keyed by milestone ID. See [Field K](../targets/field-k/adapter.rs) for scalar operands and pinned vectors and [Field E](../targets/field-e/adapter.rs) for buffers.

- `reference` decodes inputs, calls pinned Rust and encodes the result. Use [component reference access](#component-reference-access) for hidden modules. Keep protocol implementations upstream.
- `cases` streams inputs through `Cases::example`. Include positive, boundary and negative examples. Pass `Upstream` for a direct comparison, `Known(bytes)` for an independent answer or `Forbidden(bytes)` for a common wrong result. Scalar words are eight little-endian bytes. Buffer contents follow the target's encoding.
- Choose structured inputs and deterministic families in the adapter. `Cases::seeded` supplies a sample index and reproducible `sample.bytes(stream, length)` from SHA-256 of seed 1 and the sample, stream and block indices. Vary lengths or shapes as needed. The runner controls sample budgets, runs the candidate, checks the answers and records failures. Use `?` to propagate every error.

### Expected ABI errors

For a buffer contract that preserves memory on rejection, use `cases.abi_error("short-output", [[0, 24], [24, 23], [48, 0]], -1)` with a unique name, one unsigned wasm32 offset and length pair per input, then output and scratch and the expected status.

The harness passes these raw arguments directly to Wasm. It seeds up to 64 bytes at each in-bounds end of each region and compares every memory page before and after the call. A trap, a different status or any changed byte fails the case. The counterexample records the case, regions, expected status and diagnostic. This checks final memory contents only. A proof must still cover arbitrary initial states and every execution.

The scope contract supplies these expectations because the upstream Rust API does not take Wasm offsets. The runner reports these cases separately as pending until the export exists. Only ordinary examples and generated cases count toward the Rust comparison total.

## Wasm ABI v1

- **Linking.** One module per target. Import functions under the provider's exact catalogue ID and exported function name. Only direct `requires` edges are allowed. Instantiate each provider once per invocation in dependency order. No host calls, imported globals, tables or start functions. Component scopes define the exact export names, parameter types and results. Keep published signatures stable.
- **Memory.** Every memory-using module imports the same non-threaded wasm32 `(import "env" "memory" (memory 65536 65536))`. The caller supplies one fixed 4 GiB memory. No private memory, growth or implicit allocator. Pure scalar functions such as `field-k.k_add` and `field-k.k_mul` use `(i64, i64) -> i64` without memory.
- **Buffers.** Pass read-only inputs first, then output and scratch. Each region is a pair of unsigned i32 byte offset and byte length. Require eight-byte aligned starts, disjoint regions and widened bounds checks before access. The exclusive end may equal 2^32. Offset zero is valid. A single length is at most 2^32 − 1. The caller owns all storage. Write only inside output and scratch, pass bounded subregions to callees and retain no pointers. Encode words little-endian and field limbs in ascending coefficient order.
- **Returns.** Buffer functions return a nonnegative i32 count of output bytes, -1 for insufficient resources or -2 for invalid regions. Protocol rejection is encoded in output. Traps always fail. Negative results fail ordinary conformance cases and must match exactly in [expected ABI errors](#expected-abi-errors).

The entry point `verify_execution` takes five pairs in order for program, public input, proof, output and scratch. The runner reserves 8 MiB for output and gives the remaining space after output to scratch. Inputs, output and workspace must fit together. Run `./ltp test --all --ci` to check linking and access at address 0xffffffff. Runtime checks complement each component’s formal memory and import obligations.

## Execution result

[execution.rs](src/execution.rs) defines the comparison encoding. Integers are little-endian, counts and offsets are u32, vectors are count-prefixed, and E is three u64 limbs.

- Byte 1 followed by the Rust error variant in UTF-8 indicates rejection, including its layer index when present. Framing errors use `BytecodeLength` or `PublicInputLength`.
- Byte 0 precedes log memory, table rows (vector of u64), log inverse rate, bytecode point (vector of E), Keccak scalar start and exclusive end, scalars (vector of E) and openings (vector of path vectors). Each path contains the u64 leaf index, leaf words (vector of u64) and siblings (vector of 32-byte digests).

A matching run is compatibility evidence. Proof acceptance still requires the registered Rocq theorem for the assembled bytes.

## Composition regression

Run `python3 -B tests/composition/run.py` inside the pinned checker with the repository checked out and the opam environment active. The test creates a temporary registry. It first proves a consumer export with an absent provider. It then replays the provider, adds an import and a second export to the consumer and checks both consumer theorems on the changed bytes.

The Rocq statements check the parsed module shapes and a WasmCert execution returning 7 in a concrete linked store with the same memory address in both instances. They exercise proof reuse and reachability. Production contracts must additionally cover every permitted linking and every execution, including termination and memory effects.

## Component reference access

Use the public `verifier` crate first. For public items hidden by private modules, use `components::reference`. The [generator](components/prepare.py) reads the pinned verifier source blobs and appends only named re-exports to the temporary crate root. Propose new re-exports in a maintenance PR. Keep algorithm implementations upstream. The execution comparison always uses the unmodified `verifier` crate.
