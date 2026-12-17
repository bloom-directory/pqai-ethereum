# Digest representation

The `hash.halves` milestone takes an existing 32-byte digest. Every bit pattern is valid. Hashing a message belongs to the separate `hash.digest` milestone.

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

## Buffer interface

Export `hash_halves(input, input_len, out, out_len, scratch, scratch_len) -> i32` from `hash.wat`. All six arguments are unsigned i32 under [Wasm ABI v1](../../tests/README.md#wasm-abi-v1). Check these conditions in order.

| Condition | Return | Memory |
| --- | --- | --- |
| Input length differs from 32, a start is misaligned, an end exceeds 2³² or any two regions overlap | -2 | Unchanged |
| Valid regions with output capacity below 48 | -1 | Unchanged |
| Otherwise | 48 | Only bytes 0–47 relative to out may change |

All starts must be multiples of eight, including starts of empty regions. Offset zero and exclusive ends of exactly 2³² are valid. Compute ends without wrapping. Use the full declared capacities for overlap checks. An empty region shares no addresses. No scratch capacity is required. Preserve all scratch bytes and the unused output tail.

## Linking and proof

The [contract](Contract.v) binds `hash_bytes` then `e_bytes`. Require the existing codec guarantee on the provider bytes. Import `env.memory` exactly once with both limits set to 65536 pages and import `field-e.e_codec` with its six-i32 buffer signature. Resolve every codec import to the same linked provider export in the same store and share the same memory address. The observable result leaves the implementation free to encode directly.

The interface allows a typed `keccak.keccak_permute` import for the future digest milestone. Its behavior is arbitrary for this proof, so the halves guarantee cannot rely on its implementation. Extra local functions and exports are allowed. There is no private memory, start function, table, global, data or element segment.

The implementation milestone must prove the following statement in `Hash.v`.

```coq
From PQAI Require Import ArtifactBytes.
From Specs Require Import HashContract.

Theorem halves_accepted : HashContract.halves hash_bytes e_bytes.
```

Parse both assembled modules, exhibit a joint linking for each host model and cover every valid linking, caller frame, host state, initial memory and argument tuple. Each nonterminal state must step and every successor must finish. The final state must have exactly the specified return word, with unchanged host and caller. Errors preserve the entire store. Success also preserves the memory type and length, other memories and all other store components. Module validation uses wasm-tools. The theorem starts at invocation and excludes loader, JIT and physical resource limits.

## Evidence

Run `./ltp test hash.halves` and `./ltp test hash.halves --extended`. The [adapter](adapter.rs) calls the pinned Rust methods and checks word order, both round trips and both zero coefficients on every input. Fixtures include an ascending digest, zero and all-one digests, every single-bit position, swapped halves, reordered words, reversed bytes and stray high coefficients. Layout and error checks run after the Wasm export is available.
