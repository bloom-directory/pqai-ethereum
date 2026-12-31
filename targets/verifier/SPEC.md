# Execution ABI

The pinned [Rust verifier](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/lib.rs) takes a prepared program, 32 public bytes and a proof. [Lean verifyWith](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/Verifier/Lib.lean) describes acceptance. Rust also reports a checked error category or a full summary. The repository's [execution harness](../../tests/src/execution.rs) specifies the byte encoding and checks program and public input lengths before program preparation.

## What this milestone checks

`verifier.abi` checks the five regions and the two framing rules. Its component export `verifier_abi` returns a description of a well-framed request or the exact framing rejection. **A successful framing check gives no evidence that the program or proof is valid.** The harness reserves `verify_execution` for the full execution suite. The later `verifier.execution` obligation must establish program preparation, checked verification, complete proof consumption and the actual result. The two exports have the same buffer signature and distinct success formats.

## Five caller-owned regions

Export `verifier_abi(b, bl, u, ul, p, pl, q, n, r, k) -> i32` from `verifier.wat`. Each argument is an unsigned wasm32 value. All offsets and lengths are in bytes.

| Arguments | Role | Contents |
| --- | --- | --- |
| b, bl | Read-only program | Stacked little-endian u64 words |
| u, ul | Read-only public input | Four little-endian u64 words in order |
| p, pl | Read-only proof | Arbitrary bytes, including an empty proof |
| q, n | Output | Capacity for the actual response |
| r, k | Scratch | No minimum for framing, all bytes preserved |

Apply [ABI v1](../../tests/README.md#wasm-abi-v1) to the entire capacity of every region. All five starts must be multiples of eight, including starts of empty regions. Offset zero is valid. Compute exclusive ends without wrapping. An end of 2³² is valid. All ten pairs must be disjoint. Empty regions overlap nothing and adjacent nonempty regions are allowed.

## Result selection

First reject invalid regions with -2. For valid regions, select the following response in order. String bytes are ASCII without a terminator. All counts are little-endian u32.

| Condition | Response | Bytes |
| --- | --- | ---: |
| bl is not divisible by eight | 1 followed by `BytecodeLength` | 15 |
| ul differs from 32 | 1 followed by `PublicInputLength` | 18 |
| Otherwise | 2, program word count bl/8, the 32 public bytes, proof length pl | 41 |

Tag 2 belongs only to the framing export. The descriptor preserves the program word count and proof byte count separately. Program contents, program shape and proof contents do not affect it. A zero-length program is well-framed and will fail subsequent preparation with `BytecodeShape`.

If the selected response exceeds n or the nonnegative signed i32 range, return -1. Both negative statuses preserve the entire store. Otherwise return the response length and write exactly that prefix at q. Preserve every other byte, including spare output, scratch and input regions. Preserve the memory type and length, other memories, store components, host state and caller frame. The contract requires termination on every permitted execution, including malformed inputs.

## Checked response format

`checked_bytes` in Contract.v specifies the wire encoding for the later execution stage. Its result can be passed to the same size check in `deliver`. The current theorem checks the framing export only. It does not choose a checked result or impose a workspace size on the future verifier.

* Tag 1 precedes the Rust debug name of the error. `GkrLayer(n)` includes the decimal layer index. Framing errors take precedence over checked errors. A rejection is an ordinary positive-length response.
* Tag 0 precedes the complete successful summary in the order below. A vector starts with its element count as u32. All u64 words are little-endian. A scalar uses the 24-byte [Field E encoding](../field-e/SPEC.md), and a digest uses 32 bytes.

| Summary field | Encoding |
| --- | --- |
| Memory log size | u32 |
| Table rows | Vector of u64 |
| Inverse rate log | u32 |
| Bytecode point | Vector of scalars |
| Keccak scalar range | Start and exclusive end as u32 |
| Read scalars | Vector of scalars in read order |
| Read openings | Vector of vectors of paths in query order |

Each path contains the u64 leaf index, a vector of u64 leaf words and a vector of sibling digests in bottom-up order. No count may wrap. The complete response must fit both the caller's capacity and a signed i32 before delivery. The nested summary example checks all 193 bytes of a synthetic Rust encoding, including an empty path list and a sibling digest.

## Linking and replay

`abi_accepted` must establish `VerifierContract.abi` over the verifier, protocol and Field E artifacts in order. The contract requires both provider statements. It parses all three modules and binds every `protocol.protocol_parameters` and `field-e.e_codec` import to its typed provider export in one store with shared fixed 4 GiB memory. It requires an actual linking witness and covers every permitted linking. Future imports from the other catalogue dependencies have arbitrary typed behavior for this obligation.

Run `./ltp test verifier.abi --extended` for the framing adapter. It checks every partial program word, public input truncations, error priority, word order and count boundaries. The nonempty probe covers minimum and spare capacities, output canaries, alignment, all overlap pairs and high offsets. Run `./ltp test verifier --ci` to include the checked Rust execution fixtures. The runner reports Wasm coverage separately.
