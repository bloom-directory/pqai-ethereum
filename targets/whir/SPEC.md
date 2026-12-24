# WHIR opening

The `whir` target verifies the opening of the committed stack. Its first milestone, `whir.config`, derives the shape of that opening from the stack size and the code rate. The shape is a ladder of levels. Each level has a fold count, an inverse rate and a query count.

## Pairs and responses

The input contains two little-endian unsigned 64-bit words (16 bytes). Word 0 is the committed stack log. Word 1 is the inverse rate log. Both are base two. Compare each entire word before narrowing. For example, 2³² + 16 is not a valid stack log.

| Pair | Response |
| --- | --- |
| Stack log 16–30 and inverse rate log 1–4 | The number of levels, then three bytes for each level in order: fold count, inverse rate log, query count |
| Any other pair | The single byte `01` (WhirShape) |

Both ranges are inclusive. They admit 60 pairs, the same pairs for which [protocol.parameters](../protocol/SPEC.md) sets output bytes 12 and 13. An admitted pair has three to six levels, so its response takes 10, 13, 16 or 19 bytes and its first byte is never an error code. Every value fits in one byte. The largest is the query count 226.

For stack log 16 and inverse rate log 1 the response is the bytes 3, 6, 1, 223, 4, 4, 56, 4, 7, 30.

A rejected pair is a protocol result, so it is a response and not an ABI error. The response ends with its last level. There are no slots for absent levels, so no filler can be taken for a level. Bytes after the response are preserved.

Unlike [transcript.cursor](../transcript/SPEC.md), the response deliberately has no success byte, so a nonzero first byte alone is not an error. The level count already tells a ladder from an error, and ordinary test calls, which start on zeroed memory, could not show a missing `00`.

The checked verifier rejects a bad rate as PcsInverseRate and a bad stack size as CommittedSize before it opens the stack. Callers that report those categories check the pair earlier.

## Ladder

1. Level 0 folds six variables at the given inverse rate log.
2. While more than five variables remain, add a level that folds four variables, or all that remain. Its inverse rate log is the previous one plus the previous fold count minus a domain reduction. The reduction is 3 after level 0 and 1 after each later level.
3. Take the query counts for the pair from the pinned table, one count for each level.

| Stack log | Levels | Variables folded | Variables left |
| --- | --- | --- | --- |
| 16–19 | 3 | 14 | 2–5 |
| 20–23 | 4 | 18 | 2–5 |
| 24–27 | 5 | 22 | 2–5 |
| 28–30 | 6 | 26 | 2–4 |

A new level needs at least six remaining variables, so it always folds exactly four. The minimum in the Rust code never takes effect. Each level raises the inverse rate log by three, up to 19. The query counts are tabulated and follow no rule here. The [contract](Contract.v) writes the table once.

Rust also compares the number of counts with the number of levels. A mismatch is a second error, QueryCountLadder. The contract keeps this check and gives the error the single byte `02`. A checked example over all 60 pairs shows that the check always passes, and other pairs fail before it. No input returns `02`.

## Buffer ABI

Export `whir_config(input, input_len, out, out_len, scratch, scratch_len) -> i32` from `whir.wat`. All six arguments are unsigned i32 under [Wasm ABI v1](../../tests/README.md#wasm-abi-v1). Apply the first matching rule.

| Condition | Return | Memory |
| --- | --- | --- |
| Input length differs from 16, any start is misaligned, an end exceeds 2³² or any two regions overlap | -2 | Unchanged |
| Valid regions with output capacity below 19 | -1 | Unchanged |
| Otherwise, including a rejected pair | The response length: 1, 10, 13, 16 or 19 | Only the response bytes at out may change |

Use eight-byte alignment even for empty regions. Offset zero and exclusive ends of exactly 2³² are valid. Check ends without wrapping and use the full declared capacities for overlap. Empty regions occupy no addresses. The capacity rule is the same for every pair and leaves room for the longest response. No scratch space is required. Preserve scratch and the unused output tail.

## Linking

The [contract](Contract.v) binds `whir_bytes` then `protocol_bytes` and includes the full `protocol.parameters` guarantee for the provider. Import `env.memory` exactly once with both limits set to 65536 pages. Import `protocol.protocol_parameters` with the six-i32 buffer signature. Resolve it to the provider's linked export in the same store and share the same memory address. The smallest valid buffers leave no room for the provider's 88-byte record, so the implementation compares the two words itself.

Function imports from `field-k`, `field-e`, `multilinear`, `transcript`, `merkle` and `sumcheck` are allowed for the later milestones of this target. The proof must work for any typed behavior of these imports. Extra local functions and exports are allowed. There is no private memory, start function, table, global, data or element segment.

## Proof obligation

The implementation milestone must prove the following statement in `Whir.v`.

```coq
From PQAI Require Import ArtifactBytes.
From Specs Require Import WhirContract.

Theorem config_accepted : WhirContract.config whir_bytes protocol_bytes.
```

Parse both assembled modules. Exhibit a joint linking for each host and memory model and cover every linked invocation, caller, host state and initial memory. Each nonterminal state must have a step and every successor must finish. The terminal state must have the specified return word, preserving the caller and host state. Errors preserve the store. On success preserve the memory type and length, every byte outside the response, other memories and all other store components. Loader, JIT and physical resource limits are outside the statement.

## Reference and tests

The pinned Rust [table and functions](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/whir.rs#L10-L81) and [stack limits](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/layout.rs#L101-L102) supply the reference. Lean agrees on the [constants, ladder and table](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/Verifier/Parameters.lean#L37-L131). Its `ladder` returns `none` for both errors, where Rust names them. Upstream also [proves](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Proofs/lean_vm/LeanVM/Parameters/Whir.lean#L37-L44) that the ladder exists for every admitted pair.

Run `./ltp test whir.config` and `./ltp test whir.config --extended`. The [adapter](adapter.rs) takes every answer from the pinned `derive_config` and compares its counts with `whir_queries`. The answers for (16, 1) and (30, 4) are written out by hand, as in the contract. For all 60 pairs the adapter also compares the answer with the [upstream Lean test values](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Proofs/lean_vm/tests/LeanVMTests/Protocol/Verifier/Helpers.lean#L1130-L1198), read from the same checkout. It also compares every entry of the table in the contract with `whir_queries`, so a changed table cannot leave the contract behind. Negative cases cover the ring of 42 invalid neighbors and every admitted pair with bit 32 or bit 63 set in either word. Generated cases flip every single bit of either word at the corners of the window. The layouts use a pair with three levels, so they also catch writes after the last level and a capacity rule that depends on the pair.

The 77 error cases test each region rule alone. Of these, 64 break one rule: a wrong input length, a start off by two or four, two starts off by four, an end past 2³², or an overlap of two regions. Each pair overlaps in all nine ways: the second region starts before, with or after the first, and ends before, with or after it. Further overlaps share a single byte, lie above 2³¹ or reach up to 2³². Every region and every pair has its own cases. The other 13 have valid regions and too little output capacity, among them empty regions inside others, regions that touch in other orders, and regions above 2³¹. Layout and error checks run once the Wasm export exists.
