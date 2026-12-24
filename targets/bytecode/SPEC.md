# Bytecode

The `bytecode` target checks, prepares and evaluates the program that a proof is about. Its first milestone, `bytecode.shape`, decides whether a list of words is the encoding of a leanISA program. Later milestones hash and evaluate the same words.

## Program

The input is a list of little-endian unsigned 64-bit words. A program of n instructions has 16 n words, sixteen slots for each instruction. The words are stored slot by slot: slot s of instruction pc is word s · n + pc. The first n words hold slot 0 of every instruction, the next n words slot 1, and so on.

The list encodes a program exactly if n is a power of two, there are 16 n words and no further ones, and every instruction has one of these forms. Slots 0 to 2 are zero in all of them.

| Instruction | Slot 3 | Any word | Flags | Zero |
| --- | --- | --- | --- | --- |
| XOR | 1 | 4–6 | | 7–15 |
| MUL | 2 | 4–6 | | 7–15 |
| SET | 4 | 4–7 | | 8–15 |
| DEREF | 8 | 4–6 | Slots 7 and 8 hold 0 and 0, 1 and 0, or 0 and 1 | 9–15 |
| JUMP | 16 | 4–6 | | 7–15 |
| KECCAK | 32 | 4–13 | Slot 14, see below | 15 |

Compare each entire word. For example, 2³² + 1 is not the opcode of XOR.

| Bits of slot 14 of a KECCAK | Meaning | Rule |
| --- | --- | --- |
| 0 | Odd input layout | Not together with bit 2 |
| 1 | Odd output layout | Only together with bit 3 |
| 2 | Value slots | Not together with bit 0 |
| 3, 4, 5–12 | Write mode: the state, its first two cells, eight placed writes | Exactly one of these ten bits is set |
| 13–63 | | Zero |

This leaves 33 flag words: 8, 9, 10, 11, 12 and 14, and m, m + 1 and m + 4 for each other mode m = 16, 32, …, 4096.

Rust also limits n to 2³⁰. The contract keeps this bound, but no input reaches it: 2²⁴ instructions take 2³¹ bytes, and 2²⁵ would take 2³², which an unsigned 32-bit length cannot express.

## Answer

The answer is one byte, `00` for a program and `01` for any other list of words (BytecodeShape). It does not say which rule failed. The empty list and a wrong number of words also get `01`. The byte follows [transcript.cursor](../transcript/SPEC.md) and the [execution result](../../tests/README.md#execution-result), where 0 is the success.

A byte length that is not a multiple of eight is no list of words. It returns -2 instead of the answer `01`. The execution harness reports it under a name of its own, `BytecodeLength`, before `Bytecode::new` sees any word ([verify](../../tests/src/execution.rs)). The entry point therefore has to check the length before it calls this export.

## Buffer ABI

Export `bytecode_shape(input, input_len, out, out_len, scratch, scratch_len) -> i32` from `bytecode.wat`. All six arguments are unsigned i32 under [Wasm ABI v1](../../tests/README.md#wasm-abi-v1). Apply the first matching rule.

| Condition | Return | Memory |
| --- | --- | --- |
| Input length not a multiple of eight, any start misaligned, an end past 2³² or any two regions overlap | -2 | Unchanged |
| Valid regions with an empty output | -1 | Unchanged |
| Otherwise, including a rejected program | 1 | Only the byte at out may change |

Use eight-byte alignment even for empty regions. Offset zero and exclusive ends of exactly 2³² are valid. Check ends without wrapping and use the full declared capacities for overlap. Empty regions occupy no addresses. No scratch space is required. Preserve scratch and the unused output tail.

## Linking and proof

The [contract](Contract.v) binds `bytecode_bytes` then `protocol_bytes` and includes the full `protocol.parameters` guarantee for the provider. Import `env.memory` exactly once with both limits set to 65536 pages. Import `protocol.protocol_parameters` with the six-i32 buffer signature. Resolve it to the provider's linked export in the same store and share the same memory address. The smallest valid buffers leave no room for the provider's 88-byte record, so the implementation checks the number of instructions itself. Function imports from `hash` and `multilinear` are allowed for the later milestones of this target, and the proof must work for any typed behavior of them. Extra local functions and exports are allowed. There is no private memory, start function, table, global, data or element segment.

The implementation milestone must prove `Theorem shape_accepted : BytecodeContract.shape bytecode_bytes protocol_bytes.` in `Bytecode.v`. Parse both assembled modules. Exhibit a joint linking for each host and memory model and cover every linked invocation, caller, host state and initial memory. Each nonterminal state must have a step and every successor must finish. The terminal state must have the specified return word, preserving the caller and host state. Errors preserve the store. Otherwise preserve the memory type and length, every byte except the answer, other memories and all other store components. Loader, JIT and physical resource limits are outside the statement.

## Reference and tests

The pinned Rust [check](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/bytecode.rs#L103-L140) is private. The public `Bytecode::new` returns BytecodeShape exactly when it fails. Lean's [encoding](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/LeanIsa.lean#L437-L484), with its [legal flags](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/LeanIsa.lean#L130-L147), describes the same set from the other side, as the word lists that `bytecodeWords` produces.

Rust and Lean differ in what they check. Lean's [verifyWith](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/Verifier/Lib.lean#L183-L185) takes any list of words, and [buildLayout](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/Verifier/Layout.lean#L795-L807) checks only its length, a power of two from 2⁴ to 2³⁴ words, which are the lengths that Rust allows. Lean's statement is about encodings from the start, because [leanVmVerifier](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/LeanVm.lean#L27-L31) passes on `bytecodeWords` of a program. Rust receives the words from outside and rejects every list that is no encoding. The contract follows Rust.

Run `./ltp test bytecode.shape` and `./ltp test bytecode.shape --extended`. The [adapter](adapter.rs) takes every answer from the pinned `Bytecode::new`. It builds the programs itself, because the test crate does not depend on upstream's `isa`. The cases flip every bit of a program that holds every instruction, with DEREF in its three modes. They change two words at a time so that the changes cancel out in a sum. They also try every single bit as an opcode, every flag word below 2¹³, and 0 to 17 instructions followed by 0 to 15 further words.

The 67 error cases take each pair of regions in all nine ways of overlapping, each start and the input length off by 1, 2 and 4, ends past 2³², and empty regions. An error case can only expect -1 or -2, so the tests cannot show a module that refuses only some valid calls with a nonempty output, such as an empty region inside the output, an output that ends where the input starts, or an output capacity of 2³¹ or more. They also cannot show a mistake that appears only in programs above 2¹³ instructions, the largest one tested.

Rejected programs run only at address 0. Ordinary calls put the input there, and the layouts use one valid program, because only a valid one shows a missing `00`. Besides the input, the runner then watches only 64 guard bytes at each end of the unused output and of scratch. So the tests cannot show a module that accepts a wrong program at another address, for example because the end of its loop leaves out the start of the input or wraps at 2³². Nor can they show one that writes farther away when it rejects. The contract excludes all of these.
