# Keccak-f[1600]

The `keccak.permute` milestone covers one full permutation of a 200-byte state.
The caller handles absorption, padding and digest extraction separately.
Implement `keccak_permute` in `keccak.wat` and prove the [contract](Contract.v)
in `Keccak.v`.

## State and rounds

Each state consists of 25 little-endian u64 lanes. Lane (x, y) occupies bytes
8i through 8i + 7, where i = x + 5y and x and y range from 0 to 4. Every
200-byte string is valid. Return the entire state in this same order.

Follow the pinned [Rust keccak_f](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/hash.rs)
and [Lean keccakF1600](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/Keccak.lean).
Apply the 24 round constants in order, starting at index zero. Coordinates
wrap modulo five. All rotations are left rotations of 64-bit words.

1. For θ, XOR the five lanes in each column to get C[x]. XOR each lane in
   column x with C[x−1] and with C[x+1] rotated by one bit.
2. For ρ and π, rotate each updated lane by the offset at its source index
   and place it at (y, 2x + 3y). The contract reads the inverse mapping.
   For destination (u, v), the source is (u + 3v, u).
3. For χ, use the same intermediate row B for every update in that row.
   The new lane is B[x] XOR ((NOT B[x+1]) AND B[x+2]).
4. For ι, XOR the round constant into lane (0, 0).

## Buffer interface

`keccak_permute(input, input_len, out, out_len, scratch, scratch_len) -> i32`
uses six unsigned i32 arguments under [Wasm ABI v1](../../tests/README.md#wasm-abi-v1).
Import only `env.memory` with minimum and maximum both 65536 pages.
No private memory, start function, tables, globals, data or element segments
are allowed. The module may contain helper functions.

Apply the following rules in order.

| Condition | Return | Final memory |
| --- | --- | --- |
| Input length differs from 200, any start is misaligned, any exclusive end exceeds 2³², or any two regions overlap | −2 | Unchanged |
| Output capacity below 200 | −1 | Unchanged |
| Otherwise | 200 | Permuted state at out, all other bytes unchanged |

All three starts must be multiples of eight, including for empty regions.
Compute ends without wrapping. An end of exactly 2³² is valid. Empty regions
never overlap. Check the full declared capacities, including the output tail.
Scratch may be empty and must be preserved. Read the input from the initial
memory. The result must be independent of any previous output or scratch data.

## Proof obligation

```coq
From PQAI Require Import ArtifactBytes.
From Specs Require Import KeccakContract.

Theorem permute_accepted : KeccakContract.permute keccak_bytes.
```

Decode the assembled bytes with WasmCert, check the interface and exhibit a
linked store and instance for every host model. Cover every such linking,
initial memory, host state, caller frame and argument tuple. Every execution
must terminate with the required result and unchanged caller and host.
On error the entire store is unchanged. On success preserve all other store
components, other memories, and the shared memory type and length. Traps,
stuck states, divergence and alternate results fail the contract. The theorem
starts at a linked invocation and assumes the loader and physical resources
needed to supply the memory.

## Evidence

Run `./ltp scopes` and `./ltp test keccak.permute`. The [adapter](adapter.rs)
calls the pinned Rust permutation through `components::reference`. It checks
all 25 lanes of the [XKCP zero-state vector](https://github.com/XKCP/XKCP/blob/79847d2922fff4470ca640dfa9de4fd9ea8be43a/tests/TestVectors/KeccakF-1600-IntermediateValues.txt), all ones, ascending bytes, every
one-bit state and seeded states. Negative cases exclude an unchanged state,
transposed lanes and reversed byte order. The Rocq example checks all 200
output bytes for ascending input against a vector obtained from pinned Rust.

Until a module exists the harness runs the reference only. With a module,
the probe and ABI errors also exercise alignment, disjointness, spare output,
error precedence, empty regions and the 4 GiB boundary. For a proof submission
run `./ltp check keccak` and `./ltp accept keccak.permute` on the same bytes.
