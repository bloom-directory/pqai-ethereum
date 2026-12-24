# Merkle openings

The `merkle` target opens the pruned Merkle trees of a proof. Its first milestone, `merkle.hash`, computes the Keccak-256 digest of one leaf or one node. Positions, paths and roots belong to `merkle.open`.

## Two parts, one digest

`merkle_hash` takes two byte strings, `left` and `right`, and returns the digest of the bytes of `left` followed by those of `right`.

| Use | Left | Right | Pinned Rust |
| --- | --- | --- | --- |
| Node | Left child, 32 bytes | Right child, 32 bytes | `hash_pair(left, right)` |
| Leaf | Its leading zero words | Its row | `hash_leaf(image)` |

The order counts: exchanged children give another digest. The zero words count as well. The first level of WHIR has leaves of 64 words, zeros followed by the row that the proof carries. Later levels have leaves of 48 words and no zeros. A word is eight little-endian bytes, so a leaf image in memory is already the string to hash.

Both lengths must be multiples of eight, because a digest is four words and a leaf image a list of words. Nothing else limits them. Two empty parts give the digest of the empty string. Rust's `hash_pair` panics unless both children have 32 bytes. Its `hash_leaf` takes any number of words.

The [contract](Contract.v) defines both Rust functions and proves that the answer of the export is `hash_pair` for two parts of 32 bytes, and `hash_leaf` of the whole image for zero bytes and the bytes of a row.

### Why two inputs

A milestone has one export, and this one serves both Rust functions. The catalogue asks it for ordered concatenations, exchanged siblings and zero prefixes. With two inputs, all of these are part of the statement. The alternative was a single input with the complete image. It needs no copy and only 400 bytes of scratch, but its statement would repeat `hash.digest` for whole words. The price of two inputs is a copy: `hash_digest` reads one contiguous input, so scratch must hold both parts in a row.

`merkle.open` can pass an aligned part from where it lies, such as a child it has just hashed or one zero region for all leaves. It has to copy any other part to an aligned place first, and it needs that path. `transcript_cursor` writes a tag byte before its tokens, so rows and siblings do not start at a multiple of eight in its output. And Rust hashes the rows of a proof whose length is not a multiple of eight [before it rejects the proof](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/transcript.rs#L368-L371).

## Buffer ABI

Export `merkle_hash(left, left_len, right, right_len, out, out_len, scratch, scratch_len) -> i32` from `merkle.wat`. All eight arguments are unsigned i32 under [Wasm ABI v1](../../tests/README.md#wasm-abi-v1). Apply the first matching rule.

| Condition | Return | Memory |
| --- | --- | --- |
| `left_len`, `right_len` or any start is not a multiple of eight, an end exceeds 2³² or any two regions overlap | -2 | Unchanged |
| Output capacity below 32, or scratch capacity below 400 + `left_len` + `right_len` | -1 | Unchanged |
| Otherwise | 32 | The digest at out. Scratch may change. All other bytes are unchanged |

Use eight-byte alignment even for empty regions. Offset zero and exclusive ends of exactly 2³² are valid. Use the full declared capacities for the six overlap checks. Empty regions occupy no addresses. Compute ends and the scratch minimum without wrapping. The minimum can pass 2³². Then no scratch is large enough.

Scratch has room for both parts and for the 400 bytes that `hash_digest` needs. Read both parts from the initial memory. The digest must not depend on earlier contents of output or scratch.

## Linking

The contract binds `merkle_bytes`, `hash_bytes` and `keccak_bytes`. It includes the full `hash.digest` guarantee and its linking predicate, so the step from `hash` to `keccak` is part of this statement. All three modules share one store and one memory address.

Import `env.memory` exactly once with both limits set to 65536 pages. Import `hash.hash_digest` with the six-i32 buffer signature. Every import from `hash` resolves to that export of the linked provider. No other export of `hash` may be imported. Function imports from `transcript` are allowed for `merkle.open`, and the proof must work for any typed behavior of these imports. Extra local functions and exports are allowed. There is no private memory, start function, table, global, data or element segment.

The target also binds `e_bytes` and `k_bytes`, which `merkle.hash` does not use. The replay compiles the proofs of the providers, which name them.

## Proof obligation

The implementation milestone must prove the following statement in `Merkle.v`.

```coq
From PQAI Require Import ArtifactBytes.
From Specs Require Import MerkleContract.

Theorem hash_accepted : MerkleContract.hash merkle_bytes hash_bytes keccak_bytes.
```

Parse the three assembled modules. Exhibit a linking of the whole chain for each host and memory model, and cover every linked invocation, caller, host state and initial memory. Each nonterminal state must have a step and every successor must finish. The terminal state must have the specified return word, preserving the caller and host state. Errors preserve the store. On success preserve the memory type and length, every byte outside `[out, out + 32)` and scratch, other memories and all other store components. Loader, JIT and physical resource limits are outside the statement.

## Reference and tests

The pinned Rust [hash_pair and hash_leaf](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/merkle.rs#L6-L15) supply the reference. Lean hashes [leaves](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/Verifier/Transcript.lean#L283-L284) and [nodes](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/Verifier/Transcript.lean#L288-L304) in the same way.

The crate exports neither function: `hash_pair` is public in a private module, `hash_leaf` only inside the crate. A new re-export would change shared files and could not reach `hash_leaf`. So the [adapter](adapter.rs) runs both inside [Transcript::merkle](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/transcript.rs#L209-L267), which `components::reference` exposes. An opening records the digest beside every node of a path. In a tree of height one, opening both leaves yields `hash_leaf` of a row behind upstream's own zero words. In a tree of height two, opening one leaf in each half yields `hash_pair` of a leaf's digest and any sibling, on either side. The opening is unchecked, so it needs no root. Every expected digest comes from `hash_leaf` and must equal the public `keccak_hash` of the same bytes.

Run `./ltp test merkle.hash` and `./ltp test merkle.hash --extended`. The cases contain upstream's known answers split at every word, nodes from `hash_pair`, leaves of 64 words with every number of zeros, every pair of lengths up to 20 words, where a block has 17, and an input of 132,000 bytes, with both parts longer than 2¹⁶ bytes. Forbidden answers are the digests of exchanged children, of one child alone or twice, of big-endian words and of a leaf without its zeros. The layouts use a prefix and a row of different lengths above 400 bytes, so a scratch rule that forgets a part or counts one twice fails.

The error cases let each pair of regions overlap in all nine ways: the second starts before, with or after the first, and ends before, with or after it. Each start and each input length is off by 1, 2 and 4, and any two of them by 4 together. The start of an empty input is off by 4 as well. Other cases have ends past 2³², empty regions inside others, regions that touch, and a scratch that is too small, also where the minimum passes 2³². With parts of 2²⁹ bytes and a scratch one byte below the minimum, a rule that caps a part or the sum below its size fails as well.

The runner makes valid calls only with ample capacity and with the layouts above, and all these capacities are multiples of eight. So no test shows the following mistakes. The contract excludes all of them.

- More scratch than the minimum is asked for at other lengths.
- An output capacity is refused with -1 because it is 2³¹ or more, or no multiple of eight.
- `hash_digest` gets a misaligned part of a scratch whose capacity is no multiple of eight.
- The digest depends on old contents of scratch between its first and its last 64 bytes.
- A stray write goes into the unused output, more than 64 bytes from both of its ends.
- At an untested length the digest is wrong, or the call traps or never ends.
- A second call gives a wrong digest.
- `hash.hash_digest` is not imported.
