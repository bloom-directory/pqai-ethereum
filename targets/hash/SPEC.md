# Digests

The `hash` target has two milestones, both exported from `hash.wat`. The `hash.halves` milestone takes an existing 32-byte digest. Every bit pattern is valid. The `hash.digest` milestone hashes an arbitrary byte string with Keccak-256 using the `keccak.permute` provider. Each milestone can be accepted on its own.

## Word order and result

The pinned [Rust Digest](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/hash.rs#L98-L113) reads four little-endian u64 words in order. Lean [Digest256 and digestBytes](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/Keccak.lean#L109-L164) use the same order. Rust `Digest::halves` and Lean [digestHalves](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/Field.lean#L227-L233) return E(w0, w1, 0) followed by E(w2, w3, 0).

Concatenate the two canonical [field-e encodings](../field-e/SPEC.md) without a length prefix. The following ranges include both endpoints.

| Output bytes | Source | Coefficients |
| --- | --- | --- |
| 0–15 | Input bytes 0–15 | First c0 and c1 |
| 16–23 | Eight zeros | First c2 |
| 24–39 | Input bytes 16–31 | Second c0 and c1 |
| 40–47 | Eight zeros | Second c2 |

Removing both zero words recovers the digest. A byte copy with the two inserted words produces the same output, so the contract also checks the four numeric words of the ascending digest to make the little-endian convention explicit.

## Halves buffer interface

Export `hash_halves(input, input_len, out, out_len, scratch, scratch_len) -> i32` from `hash.wat`. All six arguments are unsigned i32 under [Wasm ABI v1](../../tests/README.md#wasm-abi-v1). Check these conditions in order.

| Condition | Return | Memory |
| --- | --- | --- |
| Input length differs from 32, a start is misaligned, an end exceeds 2³² or any two regions overlap | -2 | Unchanged |
| Valid regions with output capacity below 48 | -1 | Unchanged |
| Otherwise | 48 | Only bytes 0–47 relative to out may change |

All starts must be multiples of eight, including starts of empty regions. Offset zero and exclusive ends of exactly 2³² are valid. Compute ends without wrapping. Use the full declared capacities for overlap checks. An empty region shares no addresses. No scratch capacity is required. Preserve all scratch bytes and the unused output tail.

## Keccak-256 sponge

Follow the pinned [Rust keccak_hash](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/hash.rs)
with rate 136 bytes and a 200-byte state initialized to zero.

1. Split the input into consecutive 136-byte full blocks, leaving a tail of
   length `r < 136`.
2. For each full block, XOR the 136 bytes into the first 136 bytes of the state
   and apply `keccak.keccak_permute`.
3. Form the final 136-byte padded block from the tail: copy the `r` tail bytes,
   XOR `0x01` at index `r`, and XOR `0x80` at index 135 (producing `0x81` when
   `r = 135`). XOR this block into the state and apply `keccak.keccak_permute`.
4. Emit the first 32 bytes of the final state as the little-endian digest.

## Digest buffer interface

Export `hash_digest(input, input_len, out, out_len, scratch, scratch_len) -> i32`
from `hash.wat`. All six arguments are unsigned i32 under [Wasm ABI v1](../../tests/README.md#wasm-abi-v1).
Apply the following rules in order.

| Condition | Return | Final memory |
| --- | --- | --- |
| Any start is misaligned, any exclusive end exceeds 2³², or any two regions overlap | −2 | Unchanged |
| Output capacity below 32 or scratch capacity below 400 | −1 | Unchanged |
| Otherwise | 32 | 32-byte digest at out, scratch writable, all other bytes unchanged |

All three starts must be multiples of eight, including for empty regions.
Compute ends without wrapping. An end of exactly 2³² is valid. Empty regions
never overlap. Check the full declared capacities, including the output tail.
Scratch requires at least 400 bytes (two disjoint 200-byte 8-byte-aligned
state buffers for calling `keccak.keccak_permute`) and may be overwritten on
success. Read the input from the initial memory. The result must be
independent of any previous output or scratch data.

## Linking

The [contract](Contract.v) binds `hash_bytes` then `e_bytes` for `hash.halves`, and `hash_bytes` then `keccak_bytes` for `hash.digest`. Each milestone requires its provider's existing guarantee: the codec for `hash.halves` and the permutation for `hash.digest`.

Import `env.memory` exactly once with both limits set to 65536 pages. The only other imports allowed are `field-e.e_codec` and `keccak.keccak_permute`, each with the six-i32 buffer signature. `hash.halves` must import the codec and `hash.digest` the permutation. Resolve every import from a provider to that provider's linked export in the same store and share the same memory address. The observable results leave the implementation free to encode directly.

Each milestone's proof must hold for any typed behavior of the import it doesn't use, so neither guarantee can rely on the other provider. Extra local functions and exports are allowed. There is no private memory, start function, table, global, data or element segment.

## Proof obligations

The implementation milestones must prove the following statements in `Hash.v`.

```coq
From PQAI Require Import ArtifactBytes.
From Specs Require Import HashContract.

Theorem halves_accepted : HashContract.halves hash_bytes e_bytes.
Theorem digest_accepted : HashContract.digest hash_bytes keccak_bytes.
```

Parse the assembled modules, exhibit a joint linking for each host model and cover every valid linking, caller frame, host state, initial memory and argument tuple. Each nonterminal state must step and every successor must finish. The final state must have exactly the specified return word, with unchanged host and caller. Errors preserve the entire store. Success also preserves the memory type and length, other memories and all other store components. For `hash.halves`, every byte outside `[out, out + 48)` is unchanged. For `hash.digest`, every byte outside `[out, out + 32)` and `[scratch, scratch + scratch_len)` is unchanged. Module validation uses wasm-tools. The theorems start at invocation and exclude loader, JIT and physical resource limits.

## Evidence

Run `./ltp test hash.halves` and `./ltp test hash.halves --extended`. The [adapter](adapter.rs) calls the pinned Rust methods and checks word order, both round trips and both zero coefficients on every input. Fixtures include an ascending digest, zero and all-one digests, every single-bit position, swapped halves, reordered words, reversed bytes and stray high coefficients. Layout and error checks run after the Wasm export is available.

Run `./ltp scopes` and `./ltp test hash.digest`. The adapter calls the pinned upstream `keccak_hash`
and cross-checks the 11 pinned upstream Keccak-256 test vectors across block
boundaries (lengths 0, 1, 127, 128, 135, 136, 137, 200, 271, 272 and 512)
plus negative cases (empty digest, SHA3-256 `0x06` domain separation, reversed
digest) and seeded inputs. The Rocq examples in [Contract.v](Contract.v) check
lengths 0, 135, 136 and 137 directly by `vm_compute`.
