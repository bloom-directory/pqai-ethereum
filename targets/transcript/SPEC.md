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

# Transcript sponge

`transcript.sponge` starts a fresh sponge for each call and returns the sampled challenges in order. It follows the pinned [Rust Sponge and Transcript](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/transcript.rs) and [Lean duplex and squeeze](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/Verifier/Transcript.lean). The caller supplies the bytecode Fiat-Shamir IV and public input as digests. Proof transport, recording reads and grinding belong to separate milestones. No ground challenge is pending in this fragment.

## Trace format

The input starts with the 32-byte IV followed by the 32-byte public input. Zero or more 40-byte commands follow. Each command contains a little-endian u64 opcode and 32 payload bytes. Compare all 64 bits of the opcode. Ignore unused payload bytes, even when nonzero. This framing is local to the component test interface.

| Opcode | Payload | Effect |
| --- | --- | --- |
| 0 | All bytes ignored | Sample one challenge |
| 1 | First 24 bytes encode an [E scalar](../field-e/SPEC.md) | Observe the scalar |
| 2 | One 32-byte digest | Observe both [digest halves](../hash/SPEC.md), low pair first |

Concatenate the 24-byte little-endian E encodings of the samples without a count or padding. Observations alone produce no bytes. The adapter strips the command framing and feeds the observation bytes to the upstream Rust `Transcript` using `next_scalar`, `next_digest`, `sample` and `finish`.

## State transitions

1. Place the IV in lanes 0–3 and public input in lanes 4–7, in little-endian word order. Zero lanes 8–24. Apply [Keccak-f[1600]](../keccak/SPEC.md) once and start with an empty queue.
2. Before appending an observation to a full queue of four scalars, duplex the four waiting scalars. Each observation appends its three limbs followed by the tag word 1. A digest performs two such observations, so a duplex can occur between them.
3. To duplex, overwrite lanes 0–15 with the queued words in order and zero the unused rate lanes. Retain lanes 16–24. Apply one permutation and empty the queue.
4. Every sample performs a duplex, including when the queue is empty. For the resulting lanes `s`, return `E(s[0] XOR s[3], s[1] XOR s[3], s[2])`. Keep the resulting state for subsequent commands.

The example `digest_crossing` in Contract.v checks two consecutive samples against the pinned Rust result after three scalars and a digest. The adapter also tests empty traces, zero through nine observations, swapped seeds, swapped digest halves and nonzero ignored bytes.

## Wasm ABI v1

Export `transcript_sponge(input, input_len, out, out_len, scratch, scratch_len) -> i32` from `transcript.wat`. All six arguments are unsigned i32 under [ABI v1](../../tests/README.md#wasm-abi-v1). Apply these checks in order before changing memory.

| Condition | Return | Memory effect |
| --- | --- | --- |
| Any unaligned start, out-of-bounds region or pairwise overlap | -2 | Preserve the store |
| Missing seed bytes, partial command or unknown opcode anywhere | -2 | Preserve the store |
| Scratch shorter than 448 bytes, insufficient output or result longer than 2³¹ − 1 bytes | -1 | Preserve the store |
| Otherwise | 24 times the sample count | Write the result and allow changes within scratch only |

Every start is eight-byte aligned, including empty regions. Empty regions do not overlap. Exclusive ends may equal 2³². Preserve the input, unused output capacity and all bytes outside the result and scratch. The fixed workspace allows two disjoint 200-byte permutation buffers and a 48-byte digest split, even when the caller provides no output space. A seed-only trace still requires this workspace and returns zero bytes.

## Linking and proof

`sponge_accepted` must establish `TranscriptContract.sponge` on the transcript, Field E, Keccak and hash artifacts in that order. The contract requires the provider proofs, parses the modules, requires a linked witness and covers every execution in every valid linking. All instances share the same fixed 4 GiB memory. Resolve `keccak.keccak_permute` and `hash.hash_halves` to the corresponding provider exports. The hash provider and any cursor codec import share the same `field-e.e_codec` address. Any permutation import in hash resolves to the same Keccak instance. The module may expose other transcript operations.

# Transcript reads

`transcript.read` combines front-cursor proof reading with the Fiat-Shamir overwrite sponge. It covers `next_scalar`, `next_digest`, `next_scalars`, `scalars_read`, `sample` and `finish` from the pinned [Rust Transcript](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/transcript.rs) and [Lean run](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/Verifier/Transcript.lean). Back-cursor openings and grinding belong to separate milestones.

## Plan and response format

The first input is the raw proof byte string. The second input is the plan: a 64-byte seed (32-byte Fiat-Shamir IV followed by 32-byte public input) and zero or more 8-byte commands. Each command is a little-endian u32 opcode followed by a little-endian u32 count argument. Ignore the count argument for opcodes 0, 1 and 2, even when nonzero. Any opcode other than 0, 1, 2 or 3 anywhere in the plan is malformed.

Start with the seeded sponge from `transcript.sponge`, the full proof unread, and `scalars_read = 0`. Execute commands in order:

| Opcode | Proof bytes consumed | Effect | Emitted bytes on success |
| --- | --- | --- | --- |
| 0 (`sample`) | 0 | Duplex and squeeze one challenge `E`; `scalars_read` unchanged | `u32(scalars_read)` then 24-byte challenge `E` |
| 1 (`next_scalar`) | First 24 | Decode `E`, record it (`scalars_read += 1`), observe it in the sponge | `u32(scalars_read)` then 24-byte `E` |
| 2 (`next_digest`) | First 32 | Split into `(low, high)` via [hash.halves](../hash/SPEC.md), record `low` then `high` (`scalars_read += 2`), observe `low` then `high` | `u32(scalars_read)` then 24-byte `low` then 24-byte `high` |
| 3 (`next_scalars`) | First `24 * count` | Execute `next_scalar` `count` times in order (`scalars_read += count`) | `u32(scalars_read)` then `count` 24-byte `E` values in order |

`count = 0` consumes no proof bytes, leaves `scalars_read` and the sponge unchanged, and emits `u32(scalars_read)` alone.

If any read needs more proof bytes than remain, stop and return the single byte `01` (`ProofExhausted`). If any proof bytes remain after the final command, return the single byte `02` (`ProofNotConsumed`). Both outcomes discard earlier emitted bytes. On exact consumption, return `00` followed by all emitted command bytes in order.

The example `read_interleaved` in `Contract.v` checks an interleaved trace of `next_scalar`, `next_digest`, `next_scalars(2)`, `next_scalars(0)` and `sample` against pinned Rust, verifying scalar offsets, recorded halves and sampled challenges.

## Wasm ABI v1

Export `transcript_read(proof, proof_len, plan, plan_len, out, out_len, scratch, scratch_len) -> i32` from `transcript.wat`. All eight arguments are unsigned i32 under [ABI v1](../../tests/README.md#wasm-abi-v1). Apply these checks in order before changing memory.

| Condition | Return | Memory effect |
| --- | --- | --- |
| Any unaligned start, out-of-bounds region or pairwise overlap | -2 | Preserve the store |
| Plan shorter than 64 bytes, `(plan_len - 64) mod 8 != 0`, or any command opcode >= 4 | -2 | Preserve the store |
| Scratch shorter than 448 bytes, insufficient output capacity, or response longer than 2³¹ − 1 bytes | -1 | Preserve the store |
| Otherwise | Positive byte length of response including tag | Write the response prefix and allow changes within scratch only |

Every start is eight-byte aligned, including empty regions. Empty regions do not overlap. Exclusive ends may equal 2³². Preserve both inputs, unused output capacity and all bytes outside the returned output prefix and scratch. Either protocol rejection (`01` or `02`) requires one byte of output capacity and 448 bytes of scratch.

## Linking and proof

`read_accepted` must establish `TranscriptContract.read` on `transcript_bytes`, `e_bytes`, `keccak_bytes` and `hash_bytes` in that order. The contract includes `TranscriptContract.cursor` and `TranscriptContract.sponge`, parses all four modules, requires a linked witness and covers every execution in every permitted linking. All instances share the same fixed 4 GiB memory, with `field-e.e_codec`, `keccak.keccak_permute` and `hash.hash_halves` resolved to the corresponding provider exports.
