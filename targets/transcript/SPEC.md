# Proof cursors

`transcript.cursor` reads one proof byte string from both ends. The caller supplies a plan so the cursor can be tested independently of the verifier program. The plan and response tags are local to this interface. They add no bytes to leanVM proofs.

## Requests and responses

Start with the entire proof unread. Interpret the plan as a sequence of little-endian u32 commands and execute them in order.

| Command | Bytes consumed from the unread interval | Token |
| --- | --- | --- |
| 0xffffffff | First 24 | One [E scalar](../field-e/SPEC.md) decoded and encoded as three little-endian u64 words in coefficient order |
| Any other n | Last n | Those n bytes in their original order |

Zero consumes nothing. Every 24-byte scalar is valid. Payloads may split word boundaries. Both operations shorten the same interval. If a request needs more bytes than remain, stop and return the single byte `01` (ProofExhausted). If any bytes remain after the final request, return only `02` (ProofNotConsumed). Both outcomes discard earlier tokens.

On exact consumption return `00` followed by all tokens in command order, without separators. The caller knows the token widths from the plan. The result occupies one byte plus the proof length. An empty proof and empty plan succeed with just `00`.

For proof bytes 0 through 26 and commands [2, 0xffffffff, 1], the response consists of the success tag, bytes 25 and 26, bytes 0 through 23, then byte 24. Removing a proof byte causes exhaustion. Appending a byte causes incomplete consumption.

## Reference behavior

The pinned Rust [Transcript](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/transcript.rs#L145-L185) reads words from the front and slices payloads from the back. Its [finish](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/transcript.rs#L291-L295) requires an empty interval. Lean [takeScalar and takeBytesBack](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/Verifier/Transcript.lean#L223-L248) and [runProof](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/Verifier/Transcript.lean#L387-L393) give the corresponding byte operations and final check.

The Rust adapter uses [merkle](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/transcript.rs#L209-L267) to reach the private back reader. One query at height zero with equal row and leaf widths reads one suffix and no siblings. The synthetic opening disables root comparison and retains the bounds check. Appending the same zero padding to the proof and the requested length rounds the request up to whole words without changing its starting offset or whether it fits. The adapter removes padding and checks the returned bytes against the original suffix.

The adapter reserves suffixes in request order and uses a checked transcript on the remaining prefix for `next_scalar`, `finish` and the recorded scalars. When the total requested length fits, front and back reads touch disjoint bytes, so this preserves each token. Otherwise both orders report exhaustion with no trace. The adapter emits tokens in the original plan order. Sponge state, challenges, Merkle authentication and full verifier acceptance are outside this milestone.

## Wasm ABI v1

Export `transcript_cursor(proof, proof_len, plan, plan_len, out, out_len, scratch, scratch_len) -> i32` from `transcript.wat`. Treat all arguments as unsigned i32. Apply the [buffer rules](../../tests/README.md#wasm-abi-v1) in this order.

1. Return -2 if plan length is not divisible by four or any region is invalid. All four starts must be multiples of eight, even for empty buffers. Compute exclusive ends without wrapping and allow ends up to and including 2³². Full declared regions must be pairwise disjoint. Empty regions occupy no addresses.
2. Return -1 if the actual response exceeds output capacity or its length is at least 2³¹. Either protocol rejection requires just one byte of capacity.
3. Otherwise write the response and return its positive byte length, including the tag.

Both negative returns preserve the entire store. On a positive return only the returned output prefix may change. Preserve unused capacity and all scratch bytes. Minimum scratch size is zero.

## Linking and proof

The future theorem `cursor_accepted : TranscriptContract.cursor transcript_bytes e_bytes` covers the parsed transcript and field-e artifacts. The contract includes the codec guarantee and requires the typed `field-e.e_codec` import to resolve to that export in the same store with shared memory. It reuses the Field E execution and linkage definitions and the import matching approach from hash.halves. Future hash and keccak imports have arbitrary typed behavior for this obligation. Each host and memory model must admit a linked instance. Every invocation in every permitted linking must terminate, restore the caller and host state, and satisfy the result and store conditions above.
