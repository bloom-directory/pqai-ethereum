# Contributing to Stream A

## Claim a milestone

Run `./ltp next --all` and read the target files. The registry uses hyphenated target IDs and dotted milestone IDs. A claim without a milestone covers the whole target.

With no origin, `./ltp claim field-k.add` creates a branch from local main. Branches under `claim/` reserve work across this repository’s worktrees. Keep the branch until review or handoff. Removing or renaming it releases the reservation. Local mode has no timed expiry or cross-clone synchronization and reads registered scopes without hosted proof credit. Check the replay before starting work on a previously implemented target.

With an origin, the CLI uses authenticated GitHub CLI and defaults to `bloom-directory/pqai-ethereum`. Set `PQAI_REPO=owner/repo` for another upstream. Configure origin as your writable fork or the project itself and add an upstream remote for a fork. For a fork, run `git fetch upstream main` then `git switch main` and `git merge --ff-only upstream/main`. Use `origin` instead for a direct clone. Hosted discovery and claims require HEAD at the checked revision with a clean registry. If the report is pending or failed, inspect Recheck proofs before retrying. A scope claim is available only before registration. The CLI reads open PRs and the main revision’s Milestone replay check. A draft claim expires after seven days without a commit or human comment. A new commit or comment renews it. Check for a newer claim before renewing.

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

To release partial work, commit it and leave a handoff in the draft with the ID, branch and SHA, completed work, reproduction commands, first failing goal or error, next step and contributor credits. Close the draft to release the claim. For local work, share the commit and rename the branch outside `claim/`.

To take over, check `./ltp next --all` and the previous draft. Wait for closure or expiry. Any human comment can renew an open draft, so link the old PR from the new claim. Start from current main, bring over useful commits with attribution, rerun the checks and record any remaining gaps. An expired claim transfers no proof credit.

## Scope an implementation

Run `./ltp next --scope` and read the milestone in [catalogue.json](catalogue.json). Use `./ltp claim <milestone-id> --scope` for an available scope. A scope claim reserves the proposal. It does not certify the interface or authorize proof credit.

Propose SPEC.md, Contract.v, fixtures.json, milestones.json and verify.conf under the target. Use the exact catalogue ID and ordered requires list. Give every statement its own theorem and define accepted as the ordered conjunction. Preserve previous theorem types and byte bindings. Keep a stable module for operations that share an ABI. State each obligation over its required export so additional exports do not invalidate it.

Follow [Wasm ABI v1](tests/README.md#wasm-abi-v1) for imports, memory and buffer ownership. For cross-target calls, declare the provider milestone in `requires` and include its artifact records in the consumer’s verify.conf with identical names and paths. Declare imported contracts and proof sources in dependency order. Every milestone defaults to all artifacts in registry order. If a later scope adds an artifact, pin earlier milestones to their original ordered names with `artifacts` in milestones.json. The headline takes all bytes. Each milestone must bind its own module and the bytes required by its prerequisites.

Write the consumer contract to decode those bytes and resolve each import to the corresponding provider export in the same store. Prove a linking witness and cover all valid linkings. Reviewers must check this semantic connection. CI checks argument binding, prerequisite proofs and preservation of proved IDs across the tree. Replay requires the target’s own WAT. A missing external WAT has no generated byte definition. Only proofs whose ordered bindings are present can receive credit. Pin independent milestones to their own bytes before adding provider bindings. Allow room for later imports when specifying the module interface. See [the composition test](tests/README.md#composition-regression).

Run `python3 .github/scripts/catalogue.py --refresh` and include catalogue.json with the scope. Only derived readiness changes are allowed in that file on a scope PR. Run `./ltp scopes` and obtain independent review. Propose new IDs, changes to planned dependencies and reference updates separately as repository maintenance. Contributions are Apache-2.0. No seed amounts have been assigned.

### Fixtures

Every registered milestone needs positive, boundary and negative cases in the target's [fixtures.json](targets/field-k/fixtures.json). Include a pinned source or reference algorithm in `reference`, a reproducible repository-root `command`, and a `cases` object keyed by milestone ID. Each case gives `kind`, `input` and `expected`. Specify encoding, initial state, observable effects and any generation seed in SPEC.md.

Exercise a real rejection when defined. For total functions supply a distinct `forbidden` result from a plausible faulty implementation in the negative case. Cover each advertised outcome. CI checks coverage for every registered ID. Reviewers independently reproduce the results. For Field K, `field-k.<operation>` registers the scalar export `k_<operation>` with hyphens converted to underscores. Use a consistent number of 16-digit hex operands per operation. Run `node tests/field-k.mjs --require=field-k.<operation>` to require that export. Use `node tests/field-k.mjs --fixtures` to check the field examples before implementing Wasm.

### Shared proof steps

Declare `source proof` in verify.conf and use `From PQAI Require Import Steps.` in a proof module. [Steps.v](proof/Steps.v) covers WasmCert reductions including i32 and i64 operations. Proving a step still leaves the obligation to handle every possible successor. Keep target-specific lemmas in the target.

### Evolving a proved milestone

1. Freeze the proved ID, statement semantics, theorem type and ordered byte bindings. For a changed obligation, propose a new ID in the same target through catalogue maintenance. Keep both IDs reachable from the entry point.
2. Register and prove the successor alongside the original. Obtain independent review of why the successor implies the old guarantee for its callers. If it cannot, keep the original. Merge and record the main revision where both replay successfully.
3. In a separate maintenance PR, migrate consumers, update the headline, registry, fixtures and catalogue, and remove the old active ID. Append the old ID and its successor to the top-level `retired` object in catalogue.json. Link the overlap revision, proof PRs and original credits. Preserve the historical evidence in Git.
4. CI replays the base and candidate. It requires both proofs on the base and the replacement on the candidate. Retirement mappings are permanent. Never reuse an ID or infer credit for a replacement from a retired proof.
