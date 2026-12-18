# Keccak-256 Digest

The `hash.digest` milestone covers Ethereum Keccak-256 hashing over an arbitrary
byte slice using the `keccak.permute` provider. Implement `hash_digest` in
`hash.wat` and prove the [contract](Contract.v) in `Hash.v`.

## Sponge construction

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

## Buffer interface

`hash_digest(input, input_len, out, out_len, scratch, scratch_len) -> i32`
uses six unsigned i32 arguments under [Wasm ABI v1](../../tests/README.md#wasm-abi-v1).
Import `env.memory` with minimum and maximum both 65536 pages and import
`keccak.keccak_permute` with signature `(i32, i32, i32, i32, i32, i32) -> i32`.
Additional function imports from `keccak` or `field-e` are permitted for later milestones in this target.
No private memory, start function, tables, globals, data or element segments
are allowed.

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

## Proof obligation

```coq
From PQAI Require Import ArtifactBytes.
From Specs Require Import HashContract.

Theorem digest_accepted : HashContract.digest hash_bytes keccak_bytes.
```

Decode both `hash_bytes` and `keccak_bytes` with WasmCert, check the interface
and `keccak.keccak_permute` import, and exhibit a linked store and instances
sharing the same memory for every host model. Cover every such linking,
initial memory, host state, caller frame and argument tuple. Every execution
must terminate with the required result and unchanged caller and host.
On error the entire store is unchanged. On success preserve all other store
components, other memories, the shared memory type and length, and every byte
outside `[out, out + 32)` and `[scratch, scratch + scratch_len)`.

## Evidence

Run `./ltp scopes` and `./ltp test hash.digest`. The [adapter](adapter.rs)
cross-checks the 11 pinned upstream Keccak-256 test vectors across block
boundaries (lengths 0, 1, 127, 128, 135, 136, 137, 200, 271, 272 and 512)
plus negative cases (empty digest, SHA3-256 `0x06` domain separation, reversed
digest) and seeded inputs. Until
[pull/47](https://github.com/bloom-directory/pqai-ethereum/pull/47)
(maintenance PR re-exporting `keccak_hash` and `Digest`) merges, the adapter
temporarily mirrors the sponge wrapper over upstream
`components::reference::keccak_f`. The Rocq examples in [Contract.v](Contract.v) check lengths 0, 135, 136 and 137 directly
by `vm_compute`.
