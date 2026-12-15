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

## Stream A catalogue

The [machine-readable catalogue](catalogue.json) tracks 17 targets and 49 milestones for [leanVM at bc52cb9](https://github.com/leanEthereum/leanVM/tree/bc52cb9742ab423a57ce3322114b0e38b413270f). It follows program preparation and the checked `verify_execution` path through rejection or the full successful summary. See [the audit and catalogue format](CATALOGUE.md) for source coverage, scope states and the dependency graph.

Run `./ltp next --scope` for milestones ready for a contract proposal. Run `./ltp next` for registered proof work. A registered statement is only proved after successful replay. The independent mathematics and protocol security theorems belong to Stream B.

## Provenance

The CLI, replay scripts, toolchain, workflows and tests are adapted from [Left to Prove at 38c5fe3](https://github.com/bloom-directory/lefttoprove/tree/38c5fe3f7d37f35031d5062210127d7d70143960) under [Apache-2.0](LICENSE). Stream A uses library exports and its own milestone registry. See [contributing](CONTRIBUTING.md) and [reviewing](REVIEWING.md).
