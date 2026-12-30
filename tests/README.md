# Differential tests

Run from the repository root on a 64-bit host with Git, Bash, Python 3.11+ and current stable Rust with Cargo. The first run fetches the exact [catalogue](../catalogue.json) revision into the ignored `tests/target/leanVM` cache. The harness links its std-only verifier crate directly. A dirty upstream checkout stops the run.

```sh
./ltp test field-k.add
./ltp test field-k
./ltp test field-k --extended --fuel
./ltp test --all
./ltp test --all --extended
```

A missing implementation prints **reference only**. This checks reference inputs and known answers and earns no credit. With a module present, a named milestone requires its export. A target run checks all available registered exports. CI requires every proved export and rejects unknown exports. Check the output to see which operations actually ran Wasm.

Local runs assemble the working WAT. Pass `--module verifier=verifier.wasm` and repeat `--module target-id=path.wasm` for imported providers to test specific binaries. To reuse exported execution fixtures, pass `--cases DIR` once with `verifier`, `verifier.execution` or `--all`. Other selections and repeated `--cases` flags are rejected. Release runs always generate their own fixtures. In CI, `--replay DIR` consumes the exact bundle produced by the proof checker, checking revision, hashes and provider identity. Module overrides cannot be combined with replay. Wasm traps, fuel exhaustion and output discrepancies fail the suite. The harness writes failing Wasm comparisons to `tests/target/failures/counterexample.json` with inputs as byte arrays, expected and actual output, upstream pin and module hashes.

Use `--fuel` to report Wasmtime fuel per call for each milestone with a Wasm export. A single value means every sampled call cost the same. Otherwise the report gives the mean, minimum and maximum. Compare runs with the same inputs and Wasmtime version. Fuel measures Wasmtime execution cost and has no conversion to Ethereum gas or elapsed time.

The harness reads the fuel counter immediately before and after each ordinary differential call, including calls to linked providers. Reference-only cases, ABI layout and error probes, and separate execution verifier fixtures are excluded. Reporting leaves fuel limits and pass criteria unchanged.

## Coverage

| Run | Components | Execution verifier |
| --- | --- | --- |
| Local | Examples, selected deterministic families and up to 128 seeded inputs | `--all` or `verifier` runs the fixed upstream guests and five mutations per guest |
| PR and main | `--ci` runs each scope's full sample budget, harness regressions and upstream verifier unit tests | Same fixed corpus, full byte comparison when the entry point is available |
| Nightly | `--extended` runs ten times each sample budget | Upstream `--corpus` and additional proof bit flips |
| Release | All catalogue proofs required on the replay revision | Extended corpus plus Lean verdict comparison and upstream structured differential fuzzing |

The execution inputs are `bytecode.bin` (little-endian u64 words), `public_input.bin` (32 bytes) and `proof.bin` from leanVM's `formal/Proofs/lean_vm/scripts/export-verifier-fixtures-rust.sh`. Each case compares program preparation and checked `verify_execution` through the full summary or rejection category. Lean compares acceptance only.

If the Rust verifier rejects an honest fixture or accepts a mutation expected to fail, the harness saves the three inputs as tested in `tests/target/failures/rust/`. The accompanying `verdict.json` records the case name and the expected and actual verdicts. A later Rust verdict mismatch replaces these files.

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

### Buffer conformance

ABI v1 sets the write boundary. A scope may promise to preserve more memory. Record those promises from `Contract.v` under the buffer export in `target.toml`. Scalar exports omit this table.

```toml
[milestones.export.memory]
output = "returned-length"
scratch = "preserve"
on_error = "preserve"
```

| Field | Options |
| --- | --- |
| `output` | `returned-length` protects unused capacity. `capacity` allows the whole output region. |
| `scratch` | `preserve` protects all scratch bytes. `writable` permits changes inside scratch. |
| `on_error` | `preserve` protects all memory. `within-buffers` permits changes only inside in-bounds output and scratch, excluding inputs. |

Call `cases.probe(inputs, minimum_output, minimum_scratch)?` once per buffer milestone. Supply one valid input and its minimum capacities in bytes. Leave room for aligned gaps and spare capacity. Use a representative input with nonempty regions where possible. The runner obtains the answer from pinned Rust and generates layouts at nonzero offsets, with minimum and spare capacity and near the 4 GiB boundary. Shortening a required buffer by one byte must return `-1`. Misalignment, overlap and out-of-bounds regions must return `-2`.

Each layout runs in fresh memory with nonzero guard bytes. The runner checks the status, successful output and every memory page against the declared effects. Ordinary differential calls check inputs and padding and guard up to 64 bytes at each end of protected output tails and scratch. These checks observe final contents. Proofs must cover arbitrary initial states and executions.

### Expected ABI errors

Use `cases.abi_error("short-input", [[0, 23], [24, 24], [48, 0]], -2)` for additional contract-specific errors that must preserve all memory. Give a unique name, one unsigned wasm32 offset and length pair per input, then output and scratch, and the exact status. Cover domain-specific lengths, empty regions and error precedence in the adapter. The upstream Rust API does not take Wasm offsets.

Layout and error cases are reported separately as pending until the export exists. Failures record the raw regions, expected status and diagnostic alongside the revision and module hashes.

## Wasm ABI v1

- **Linking.** One module per target. Import functions under the provider's exact catalogue ID and exported function name. Only direct `requires` edges are allowed. Instantiate each provider once per invocation in dependency order. No host calls, imported globals, tables or start functions. Component scopes define the exact export names, parameter types, results and [memory guarantees](#buffer-conformance). Keep published signatures stable.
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
