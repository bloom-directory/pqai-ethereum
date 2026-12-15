# Contributing to Stream A

## Claim a milestone

Run `./ltp next --all` and read the target files. The registry uses hyphenated target IDs (`field-k` for the proposal’s `field.k`) and dotted milestone IDs. A claim without a milestone covers the whole target.

With no origin, `./ltp claim field-k.add` creates a branch from local main. Branches under `claim/` reserve work across this repository’s worktrees. Keep the branch until review or handoff. Removing or renaming it releases the reservation. Local mode has no timed expiry or cross-clone synchronization and reads registered scopes without hosted proof credit. Check the replay before starting work on a previously implemented target.

With an origin, the CLI uses authenticated GitHub CLI and defaults to `bloom-directory/pqai-ethereum`. Set `PQAI_REPO=owner/repo` for another upstream. Configure origin as your writable fork or the project itself and add an upstream remote for a fork. Keep main current. The CLI reads open PRs and the main revision’s Milestone replay check. A draft claim expires after seven days without a commit or human comment. A new commit or comment renews it. Coordinate on the PR before taking over expired work.

A proof PR has these lines once each, with accurate attribution. Set LTP_AGENT and LTP_MODEL before claiming or edit the draft. Use none for unaided work and unknown for an unknown model.

```text
Target: field-k
Contribution: proof
Obligation: field-k.add
Agent: <agent>
Model: <model>
```

## Replay

Use Docker with linux/amd64 support, Node.js and wasm-tools 1.252.0. The checker image tag hashes [.github/proof-toolchain](.github/proof-toolchain/Dockerfile). The CLI can reuse a cached Left to Prove image with that tag, pull the project image or build locally. LTP_IMAGE selects an explicit local image.

```sh
./ltp scopes                       # Before implementation, compile registered statements
node tests/field-k.mjs             # After writing k.wat
./ltp check field-k                # Replay the working tree with the proof
./ltp accept field-k.add           # Check the claim against main
python3 -B -m unittest discover -s .github/scripts
```

For native replay, install the Dockerfile versions, build the listed WasmCert targets at the revision in [.github/verify.conf](.github/verify.conf), set WASMCERT to that checkout and run `./ltp check field-k --native`. Use `./verify --list` for registered target names. Scope-only entries need an implementation before `./verify` can replay them.

## Submit or hand off

Keep proof changes under the target directory. Preserve existing proofs. Do not edit trusted inputs or fixtures to pass. Use the exact milestone theorem type and avoid the headline name in proof code. No admissions, new axioms or unreviewed assumptions. Record the commands, results, assumptions, artifact hash, timing and contributors. Commit locally for review. For hosted work, fill in the draft and use `./ltp submit` to push and request review.

For a new milestone on an existing target, use `./ltp claim field-k.mul --scope` as a pattern. Propose the SPEC.md, Contract.v, fixtures.json, milestones.json and verify.conf changes separately. Give each statement a unique theorem and list prerequisite milestone IDs in requires. Define accepted as the ordered conjunction. New targets begin with a manual scope PR using the same metadata. Obtain independent review before implementing against the merged scope. Contributions are Apache-2.0. No seed amounts have been assigned.
