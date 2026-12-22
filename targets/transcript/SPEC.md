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
