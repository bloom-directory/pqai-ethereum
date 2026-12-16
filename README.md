# pqai-ethereum.org

This project builds an independent WebAssembly verifier for leanVM execution proofs. Rocq and WasmCert check claims about the exact bytes assembled from WAT. The [verifier test interface](tests/README.md) defines how to compare candidates with upstream.

## First claim

For hosted work, authenticate GitHub CLI with `gh auth login`. Use a writable personal fork as `origin` and `bloom-directory/pqai-ethereum` as `upstream`, or a writable clone of the project. Start from the exact upstream main commit with a clean working tree. Claim one milestone and wait for CI confirmation. Drafts expire after two idle days. Discovery requires that revision’s successful Milestone replay. See [claim setup](CONTRIBUTING.md#claim-a-milestone).

Find available work on the current revision.

```sh
./ltp next --all          # Proofs
./ltp next --scope --all  # Scopes
```

Replace `<id>` with a dotted milestone from the list. Preview a proof with `./ltp claim <id> --dry-run` or a scope with `./ltp claim <id> --scope --dry-run`. Remove `--dry-run` to claim it.

For a completed example, see [**field-k.add**](targets/field-k/FieldK.v). It proves that the Wasm export terminates with the correct sum. Addition in this field uses carry-less XOR instead of integer `i64.add`.

Read [join.txt](join.txt) before claiming. Discovery needs Git, a POSIX shell and Python 3.10+. Replay uses Docker. Differential tests require current stable Rust with Cargo. They run the pinned reference alone until a Wasm implementation is present. In a checkout without an origin, claims are local Git branches. No website is required.

## From a claim to a validated verifier

A [scope claim](CONTRIBUTING.md#scope-an-implementation) defines what to prove. A [proof claim](CONTRIBUTING.md#claim-a-milestone) supplies the implementation and its proof. After [independent review](REVIEWING.md) and merge, only the successful replay for that main revision grants credit.

[![Workflow from scope and proof claims through CI, review, main replay and release validation](docs/workflow.svg)](docs/workflow.svg)

The [release check](tests/README.md#coverage) requires every catalogue proof, the exact replay bundle and the pinned Lean verifier. The resulting deployment includes `verifier.wasm` and any provider modules it imports. Keep their hashes and the checked revision together.

## Stream A catalogue

The [machine-readable catalogue](catalogue.json) tracks 17 targets and 49 milestones for [leanVM at bc52cb9](https://github.com/leanEthereum/leanVM/tree/bc52cb9742ab423a57ce3322114b0e38b413270f). It follows program preparation and the checked `verify_execution` path through rejection or the full successful summary. See [the audit and catalogue format](CATALOGUE.md) for source coverage, scope states and the dependency graph.

Run `./ltp next --scope` for milestones ready for a contract proposal. Run `./ltp next` for registered proof work. A registered statement is only proved after successful replay. The independent mathematics and protocol security theorems belong to Stream B.

## Provenance

The CLI, replay scripts, toolchain, workflows and tests are adapted from [Left to Prove at 38c5fe3](https://github.com/bloom-directory/lefttoprove/tree/38c5fe3f7d37f35031d5062210127d7d70143960) under [Apache-2.0](LICENSE). Stream A uses library exports and its own milestone registry. See [contributing](CONTRIBUTING.md) and [reviewing](REVIEWING.md).

## Contribution cards

The public ledger cannot read private replays, so the card job skips while this repository is private. After a successful Recheck proofs run on main in the public repository, the Contribution cards workflow waits up to 15 minutes for the site's ten-minute ledger refresh. It checks the merged PR and author before posting a shareable card. Only credited proof milestones count. The next successful run also checks the previous three days of ledger entries for missed comments. A marker on the GitHub Actions bot's comment prevents duplicates.

Deploy the platform's `/cards.json` and `/cards/<pr>` routes first. The workflow uses the built-in GitHub token. To retry after a site outage, rerun the card job within the three-day window. Card delivery is independent of proof verification.
