# Field E

The module `e.wat` exports `e_codec` and gains `e_add` at the addition milestone, `e_mul` at the multiplication milestone and `e_powers` at the powers milestone. Prove the [contract](Contract.v) in `FieldE.v`, preserving the earlier exports on the new bytes.

## Representation and result

An element of E = K[y] / (y³ + y + 1) is c0 + c1·y + c2·y², with each limb an element of K. Its wire form is 24 bytes: c0, then c1, then c2, each a little-endian u64. Every 24-byte string is the encoding of exactly one element, so decoding never rejects.

The pinned sources agree. Rust [`E::to_bytes`](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/field.rs) and Lean [`E.toBytes`](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/Field.lean) append c0, c1 and c2 in that order. Both transcript readers take three little-endian words, the y⁰ word first. Upstream has no public byte decoder, and running out of proof bytes is a failure of the transcript cursor. A wrong input length is therefore a caller error here.

`e_codec` decodes the input and encodes the element to output. Because both buffers use the canonical encoding, this equals a 24-byte copy, and **the export alone cannot reveal limb order**. `encode` and `decode` in the contract fix the order for this and later milestones, with two checked examples on the bytes 0 to 23. Fixtures reject reversed limbs and reversed bytes.

## Codec interface

`e_codec : (input, input_len, out, out_len, scratch, scratch_len) -> i32`, all i32 and unsigned, following [Wasm ABI v1](../../tests/README.md).

| Condition, checked in this order | Result | Memory |
| --- | --- | --- |
| `input_len` is not 24, a start is not a multiple of 8, an exclusive end exceeds 2³², or two regions share an address | -2 | unchanged |
| `out_len` is below 24 | -1 | unchanged |
| otherwise | 24 | the encoding at `out`, every other byte unchanged |

- An exclusive end of exactly 2³² and offset zero are valid. Bounds must be computed without 32-bit wrapping.
- Start and end rules also apply to empty regions. An empty region shares no address with any other.
- `out_len` may exceed 24. The rest of output and all of scratch stay unchanged. Scratch may be empty.
- ABI v1 does not order -2 and -1 or describe a wrong input length. The table settles both for this export.

Import `env.memory` with limits 65536 and 65536 exactly once. The only other permitted imports are functions from `field-k`, which later milestones need. No start, private memory, tables, globals, data or element segments. Extra types, functions and exports are allowed.

## Addition

The pinned [Rust implementation of Add for E](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/field.rs#L183-L188) XORs corresponding words. In [Lean](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/Field.lean#L163), `E.add` applies `K.add` independently to each pair of coefficients. Both compute the same sum because K has characteristic two. No carries pass between bits or coefficients. Adding an element to itself gives 24 zero bytes.

`e_add(left, left_len, right, right_len, out, out_len, scratch, scratch_len) -> i32` takes eight unsigned i32 arguments under the same ABI. Check the following cases in order.

| Condition | Result | Memory |
| --- | --- | --- |
| Either input length differs from 24, a start is misaligned, an exclusive end exceeds 2³², or any two of the four regions overlap | -2 | unchanged |
| The regions are valid and `out_len` is below 24 | -1 | unchanged |
| Otherwise | 24 | only the first 24 bytes at `out` may change |

Use the codec's alignment, empty-region and bound rules for all four regions. Check disjointness over the full declared capacities. Equal input values are legal in distinct buffers. Passing the same buffer twice is invalid. No scratch capacity is required. Decode both original inputs, add coefficient by coefficient and encode the sum at `out`. Preserve the unused output tail and all scratch bytes.

## Multiplication

Multiply the elements as polynomials in y, then reduce with y³ = y + 1 and y⁴ = y² + y. For a0 + a1·y + a2·y² and b0 + b1·y + b2·y² the product has these coefficients. All sums and products of coefficients are those of [K](../field-k/SPEC.md).

| Coefficient | Value |
| --- | --- |
| c0 | a0·b0 + a1·b2 + a2·b1 |
| c1 | a0·b1 + a1·b0 + a1·b2 + a2·b1 + a2·b2 |
| c2 | a0·b2 + a1·b1 + a2·b0 + a2·b2 |

For example, y times y² is y + 1, and y² times y² is y² + y. Every pair of elements has a product, so no value is rejected.

The pinned sources agree. Lean [`E.mul`](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/Field.lean#L165-L173) collects the five coefficients of the plain product and folds the last two back, as the contract does. Rust [`Mul` for E](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/field.rs#L196-L208) obtains the same coefficients from six carry-less products and reduces each limb in K once, at the end. The reduction in K is linear, so both give the same element.

Rust has two more ways to multiply. [`Mul<K>` for E](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/field.rs#L210-L219) multiplies every coefficient by one element of K. [`Scaled`](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/field.rs#L251-L295) tabulates multiples of one fixed element and returns its product with any other. The same export covers both. Lean has neither. Where Rust uses `Mul<K>`, Lean multiplies by the embedded element. Where Rust uses `Scaled`, Lean uses the plain product.

K embeds in E as the constant coefficient. Rust [`From<K>` for E](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/field.rs#L177-L181) and Lean [`ofK`](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/Field.lean#L153-L154) agree. The wire form is the word followed by sixteen zero bytes. The contract proves that the product with an embedded element equals scaling every coefficient. To scale, pass the embedded element as `right`. A bare eight-byte word has the wrong input length.

`e_mul(left, left_len, right, right_len, out, out_len, scratch, scratch_len) -> i32` takes the same eight arguments as `e_add`. Check the following cases in order.

| Condition | Result | Memory |
| --- | --- | --- |
| Either input length differs from 24, a start is misaligned, an exclusive end exceeds 2³², or any two of the four regions overlap | -2 | unchanged |
| The regions are valid and `out_len` is below 24 | -1 | unchanged |
| Otherwise | 24 | only the first 24 bytes at `out` may change |

The region rules are those of addition, over the full declared capacities. To square an element, pass it in two distinct buffers. No scratch capacity is required. Decode both original inputs and encode their product at `out`. Preserve the unused output tail and all scratch bytes.

## Powers

The powers of an element a start at a⁰ = 1, and each one is the one before times a. Zero is no exception, so 0⁰ = 1. `e_powers` writes them for a range of exponents in ascending order.

`e_powers(base, base_len, range, range_len, out, out_len, scratch, scratch_len) -> i32` takes the same eight arguments as `e_mul`. `base` is one element. `range` is 16 bytes, the first exponent and then the count, each a little-endian u64. Element i of the output is a to the power first + i. A milestone has one export, and this one serves all three operations in the catalogue.

| Operation | First exponent | Count |
| --- | --- | --- |
| Square, Rust [`E::square`](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/field.rs#L144-L148) | 2 | 1 |
| One power, Rust [`E::pow`](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/field.rs#L155-L165) | n | 1 |
| Challenge powers, Rust [`powers`](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/crates/verifier/src/field.rs#L297-L302) | 0 | n |

Rust and Lean compute one power by squaring ([`E.pow`](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/Field.lean#L187-L188)) and a list by repeated multiplication ([`powers`](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/formal/Spec/Verifier/Multilinear.lean#L41-L45)). The contract has one definition, repeated multiplication from one. All of them give the same elements because multiplication in E is associative. The contract does not prove that. An implementation that squares needs it in its proof. The square of a0 + a1·y + a2·y² is a0² + a2²·y + (a1² + a2²)·y², because the cross terms cancel.

Check the following cases in order.

| Condition | Result | Memory |
| --- | --- | --- |
| `base_len` is not 24, `range_len` is not 16, a start is misaligned, an exclusive end exceeds 2³², or any two of the four regions overlap | -2 | unchanged |
| The regions are valid, and 24 · count is above `out_len` or at least 2³¹ | -1 | unchanged |
| Otherwise | 24 · count | only the first 24 · count bytes at `out` may change |

- The region rules are those of addition, over the full declared capacities. The values in `base` and `range` cannot make them fail.
- The result is a nonnegative i32, so the largest count is 89478485. The count has 64 bits. Compare it without wrapping.
- A count of zero is valid with any first exponent. It returns 0, writes nothing and needs no output.
- The exponent does not wrap at 2⁶⁴. A range that starts at 2⁶⁴ - 1 continues with a to the power 2⁶⁴.
- No scratch capacity is required. Read both inputs from the initial memory. Preserve the unused output tail and all scratch bytes.

## Proof obligations

```coq
From PQAI Require Import ArtifactBytes.
From Specs Require Import FieldEContract.

Theorem codec_accepted : FieldEContract.codec e_bytes.
Theorem add_accepted : FieldEContract.add e_bytes k_bytes.
Theorem mul_accepted : FieldEContract.mul e_bytes k_bytes.
Theorem powers_accepted : FieldEContract.powers e_bytes k_bytes.
```

- Decode the generated bytes using WasmCert and satisfy `interface`.
- Exhibit a store and instance that link the module to a 4 GiB memory for each host model. Cover every such linking, memory content, caller frame, host state and argument. Imported functions have their declared types and otherwise arbitrary behavior, so the codec cannot depend on them.
- Prove `finishes` for the invocation. Each nonterminal state has a step and every successor must finish. Each terminal state holds one i32 and satisfies `outcome`, with unchanged host state and caller frame. On success the other memories, all other store components, and the memory's type and length are unchanged. Traps, stuck calls, divergence, stray writes and alternate answers fail this statement.

The codec keeps its original binding to `e_bytes` alone. Addition binds `e_bytes` and then `k_bytes`. It requires the existing `field-k.add` guarantee for those provider bytes and an import of `field-k.k_add` with type `(i64, i64) -> i64`. Resolve every function import by name and type against one instance of the decoded K module in the same store. The import order determines the function index prefix. Each `k_add` import must refer to the provider's linked export address.

Multiplication has the same bindings in the same order. It requires the existing `field-k.mul` guarantee and an import of `field-k.k_mul` with type `(i64, i64) -> i64`. Its imports resolve in the same way, with each `k_mul` import referring to the provider's linked export address.

Powers have the same bindings in the same order. They require the existing `field-k.square` guarantee and an import of `field-k.k_square` with type `(i64) -> i64`. Their imports resolve in the same way, with each `k_square` import referring to the provider's linked export address.

For addition, multiplication and powers, exhibit a joint linking for every host model and prove `finishes` with `add_outcome`, `mul_outcome` or `powers_outcome` for every such linking and all eight arguments. Preserve the host state and caller frame. The same store guarantees apply to every export, including preservation of all other memories. These obligations constrain observable results independently of how many calls the implementation makes.

## Evidence

Run `./ltp test field-e` and `./ltp test field-e --extended` to cover all milestones. The addition adapter calls upstream Rust and checks every result against bytewise XOR. Examples cover an asymmetric known answer, cancellation, both zero identities and single-bit differences at all 192 positions. Negative examples reject a copied operand, constant zero and integer addition. Buffer layouts and error cases remain pending until the module exports `e_add`.

Run `./ltp test field-e.mul` once the module exports `e_mul`. Until then the target run checks the reference alone. For every input the adapter checks E times E, `Scaled` with either operand fixed and, for an embedded operand, E times K against direct convolution over K. The crate keeps `Scaled` and `powers` in a private module, and [`components::reference`](../../tests/README.md#component-reference-access) does not re-export them. Until a maintenance change adds them to that list, the adapter compiles the pinned `field.rs` by path for these cross-checks. The expected bytes come from the public crate.

Known answers cover the nine products of 1, y and y², the four vectors of the pinned Rust tests in both orders with their squares, and scaling by x at the top bit of a limb. Further cases cover zero, one and dense scalars, the upstream corner words in every pair of limbs and each single bit of either operand. Negative examples reject a wrong modulus, a lost y³ or y⁴ term, swapped, reversed or big-endian limbs, limbs multiplied in pairs, scaling of one coefficient alone and embedding in another coordinate. Half of the seeded samples embed one operand. The layout probe multiplies an element by its inverse, so two limbs of the product are zero and still have to be written.

The generated layouts shift starts by one byte and overlap regions in one direction only. The invalid error cases add input lengths from zero to two elements, starts off by two or four bytes, ends just past 2³², an overlap of each pair in every possible way and regions that span nearly all memory. In each pair the second region starts before, with or after the first and ends before, with or after it, so in-place calls are among the cases. Two inputs overlap in only three of these nine ways, because both have 24 bytes. Each case breaks one rule for one region or pair, and many also have a short output, so that -2 must come first. The valid ones place empty regions inside others and let regions touch in different orders.

Run `./ltp test field-e.powers` once the module exports `e_powers`. The adapter takes the first power from upstream `E::pow` and multiplies by the base for the rest. It checks each exponent below 2⁶⁴ against `E::pow`, squaring against `E::square`, and every list that starts at zero against upstream `powers`, which it reads from the private module as above.

The powers of y repeat after seven, which gives known answers for small exponents and for ranges past 2⁶⁴. Others are the squares in the pinned Rust tests, x⁶⁴, and the power 2⁶⁴, which fixes K and sends y to y². Further cases cover exponent zero, empty ranges, zero and one as the base, each single bit of the exponent and a list of 512, the most stacked claims the verifier allows. Negative examples reject a list that starts at a, a reversed list, exponents that are off by one, cut to 32 bits or wrapped at 2⁶⁴, and squares of the coefficients that are not folded. The error cases are those of multiplication with a 16-byte second input.

The runner fills the inputs of an error case itself, and each one that must return -1 has the count 0x5a5a5a5a5a5a5a5a. The tests therefore cannot show that an empty range with invalid regions returns -2 or that the upper half of the count is read. Nor can they show that a count returns -1 when its product with 24 wraps in 64 bits to a value within `out_len`, or when its answer fits `out_len` but has 2³¹ bytes or more. No answer in them crosses address 2³¹ or ends at 2³², and none has more than 512 powers. The contract covers all of these.

Run `./ltp test field-e.codec`. The adapter reads three words as the upstream transcript does and calls upstream `E::to_bytes`. Known answers cover asymmetric limbs, the low and high bit of each limb, zeros and ones. The [adapter](adapter.rs) supplies a valid probe and codec-specific errors. The runner checks [declared memory effects](target.toml) on successful layouts and both negative results, including precedence, alignment, overlap and the 4 GiB boundary, once the Wasm export exists. The theorem covers all inputs and initial states. Module validation uses wasm-tools. The theorem starts at a linked invocation and does not verify a production loader, JIT or physical resource limits.
