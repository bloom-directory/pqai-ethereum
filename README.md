# PQAI Ethereum

Stream A of the [leanVM proposal](https://gist.github.com/GavinPacini/d603a00bf26de86ece44a71fa8b6e3c0) builds an independent WebAssembly execution-proof verifier. Each proof must describe the bytes assembled from the submitted WAT. Rocq and WasmCert provide the semantics and proof checker.

## First claim

[**field-k.add**](targets/field-k/SPEC.md) asks for one pure Wasm export and a proof that every call terminates with the right 64-bit sum. Its contract is registered. The implementation and proof are open.

```sh
./ltp next
./ltp claim field-k.add --dry-run
./ltp scopes
```

Read [join.txt](join.txt) before claiming. Discovery needs Git, a POSIX shell and Python 3.10+. Replay uses Docker. In a checkout without an origin, claims are local Git branches. No website is required.

## Where the components fit

The initial reference is [leanVM at ee8618e](https://github.com/leanEthereum/leanVM/tree/ee8618e28873bf00a783eeeb1c41b690ddda5469). The long-term boundary is the checked `verify_execution` path, including rejection and successful summary contents. Never use `replay_unchecked` as an acceptance oracle.

| Work | Inputs and intended use |
| --- | --- |
| Base field K | Start with addition. Scope multiplication, squaring and inversion separately. |
| Extension field E | Three K limbs with reduction by y³ + y + 1. |
| Keccak and hash | Develop in parallel with field arithmetic. Pin byte order, padding and domains. |
| Transcript and Merkle | Compose field codecs, proof reading and protocol hashes. |
| Multilinear, layout, bus, ring switching, WHIR and Keccak GKR | Use the field, transcript and commitment layers for verifier checks. |
| Bytecode and verifier | Bind program preparation, public input and proof parsing to the checked execution result. |

Only registered milestones are claimable as proofs. Future dependencies are provisional. Pin limits, encodings and rejection cases before composition. Compare later implementations against Rust and executable Lean, benchmark them, and record disagreements. The independent algebra and protocol security theorems belong to Stream B. No verifier, soundness or post-quantum security claim follows from this pilot.

## Provenance

The CLI, replay scripts, toolchain, workflows and tests are adapted from [Left to Prove at 38c5fe3](https://github.com/bloom-directory/lefttoprove/tree/38c5fe3f7d37f35031d5062210127d7d70143960) under [Apache-2.0](LICENSE). Stream A uses library exports and its own milestone registry. See [contributing](CONTRIBUTING.md) and [reviewing](REVIEWING.md).
