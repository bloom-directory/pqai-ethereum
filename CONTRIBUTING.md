# Contributing to Stream A

## Claim a milestone

Discovery, claiming, confirmation and submission require a GitHub remote and an authenticated GitHub CLI, including dry runs. Sign in with `gh auth login`. For a new personal fork, run these commands.

```sh
gh repo fork bloom-directory/pqai-ethereum --clone
cd pqai-ethereum
git remote -v
```

Use your personal fork as `origin` and the project as `upstream`. For an existing clone, check the remotes before adding missing ones with `git remote add origin https://github.com/YOUR-LOGIN/pqai-ethereum.git` and `git remote add upstream https://github.com/bloom-directory/pqai-ethereum.git`. Organisation-owned forks are rejected before a push. Contributors with write access can use the project directly as `origin`. Set `PQAI_REPO=owner/repo` for another upstream.

Sync with `git fetch upstream main`, `git switch main` and `git merge --ff-only upstream/main`. Use `origin` instead for a direct clone. Discovery and claims require HEAD at the checked revision with a clean registry. Claiming also requires a fully clean working tree. If the report is pending or failed, inspect Recheck proofs before retrying.

Run `./ltp next --all` for proofs or `./ltp next --scope --all` for scopes and read the target files. Use the selected milestone as `<id>` and the part before the dot as `<target>`. The registry uses hyphenated target IDs and dotted milestone IDs. Reserve exactly one dotted milestone per PR. Other milestones in the same directory stay available. Coordinate changes to shared files with their authors.

The CLI reads open PRs and the main revision’s Milestone replay check. Run `./ltp claim <id>` for a proof or add `--scope` for a scope. Wait for CI to confirm the draft with `claim:<kind>:<id>` before starting. Among simultaneous eligible claims, the lowest PR number wins. A confirmed owner keeps priority. Close a losing `claim-conflict` PR and choose another milestone. If the CLI times out, wait for main replay and run `./ltp confirm` on the same branch. This waits for the existing draft without pushing or opening a second PR. If Review submission failed while waiting for ownership, edit the PR description after confirmation to trigger a fresh review. Keep the claim fields fixed. Both `./ltp submit` and CI recheck ownership.

Drafts expire after **48 hours** without a push to the PR branch or a new PR conversation comment by the claimant. GitHub timestamps the author’s push through the Claim leases synchronization run. Local Git commit dates and other people’s comments do not renew the claim. CI reconciles claims on PR activity, after successful main replay and hourly. Once labelled `claim-expired`, a draft may renew on new activity only if the milestone is still free. Wait for confirmation again. Ready PRs do not expire. Closing a PR releases its claim.

A proof PR has these lines once each, with accurate attribution. Set LTP_AGENT and LTP_MODEL before claiming or edit the draft. Use none for unaided work and unknown for an unknown model.

```text
Target: <target>
Contribution: proof
Obligation: <id>
Agent: <agent>
Model: <model>
```

## Replay

With a GitHub remote, `./ltp accept` fetches the project’s current `main` before checking the proof. It uses `upstream` for a personal fork or `origin` for a direct clone. If the fetch fails, acceptance stops. In a checkout without `origin`, target inference and `./ltp accept` use local `main` as the base. Local checks do not reserve milestones or grant credit.

Use Docker with linux/amd64 support, current stable Rust and Cargo for tests, and wasm-tools 1.252.0 for native replay. The checker image tag hashes [.github/proof-toolchain](.github/proof-toolchain/Dockerfile). The CLI can reuse a cached Left to Prove image with that tag, pull the project image or build locally. LTP_IMAGE selects an explicit local image.

```sh
printf 'Proof milestone ID: '
read -r id
./ltp scopes                       # Before implementation, compile registered statements
./ltp test "$id"                   # Compare the milestone with upstream Rust
./ltp check "${id%%.*}"             # Replay the working tree with the proof
./ltp accept "$id"                 # Check the claim against main
python3 -B -m unittest discover -s .github/scripts
```

For native replay, install the Dockerfile versions, build the listed WasmCert targets at the revision in [.github/verify.conf](.github/verify.conf), set WASMCERT to that checkout and run `./ltp check <target> --native`. Use `./verify --list` for registered target names. Scope-only entries need an implementation before `./verify` can replay them.

## Submit or hand off

Keep proof changes under the target directory. Preserve existing proofs. Do not edit trusted inputs or fixtures to pass. Use the exact milestone theorem type and avoid the headline name in proof code. No admissions, new axioms or unreviewed assumptions. Record the commands, results, assumptions, artifact hash, timing and contributors. Commit locally for review. Fill in the draft and use `./ltp submit` to push and request review. Both submission and its dry run use `./ltp accept <id>` for the claimed proof before rechecking ownership.

To release partial work, commit it and leave a handoff in the draft with the ID, branch and SHA, completed work, reproduction commands, first failing goal or error, next step and contributor credits. Close the draft to release the claim.

To take over, check `./ltp next --all` and the previous draft. Wait for closure or expiry. Link the old PR from the new claim and wait for CI confirmation. Start from current main, bring over useful commits with attribution, rerun the checks and record any remaining gaps. An expired claim transfers no proof credit.

## Scope an implementation

Run `./ltp next --scope --all` and read the milestone in [catalogue.json](catalogue.json). Use `./ltp claim <milestone-id> --scope` for an available scope. A scope claim reserves the proposal. It does not certify the interface or authorize proof credit.

Propose SPEC.md, Contract.v, adapter.rs, target.toml and verify.conf under the target. Use the exact catalogue ID and ordered requires list. Give every statement its own theorem and define accepted as the ordered conjunction. A scope addition must preserve existing statement and theorem names, prerequisites, resolved artifact names and paths in order, contract bindings, export signatures and memory guarantees, even for open proofs. Use maintenance for intentional revisions. Reviewers must still check the mathematical meaning and adapter behavior. Declare exactly one owned artifact under `targets/<target>/`. Keep its module stable across milestones. The published workspace shares contract modules, proof filenames and artifact names across targets. Choose unique names within each group. Reuse the same names and paths when sharing provider files. State each obligation over its required export so additional exports do not invalidate it.

Follow [Wasm ABI v1](tests/README.md#wasm-abi-v1) for imports, memory and buffer ownership. For cross-target calls, declare the provider milestone in `requires` and include its artifact records in the consumer’s verify.conf with identical names and paths. Declare imported contracts and proof sources in dependency order. Every milestone defaults to all artifacts in registry order. If a later scope adds an artifact, pin earlier milestones to their original ordered names with `artifacts` in target.toml. The headline takes all bytes. Each milestone must bind its own module and the bytes required by its prerequisites.

Write the consumer contract to decode those bytes and resolve each import to the corresponding provider export in the same store. Prove a linking witness and cover all valid linkings. Reviewers must check this semantic connection. CI checks argument binding, prerequisite proofs and preservation of proved IDs across the tree. Replay requires the target’s own WAT. A missing external WAT has no generated byte definition. Only proofs whose ordered bindings are present can receive credit. Pin independent milestones to their own bytes before adding provider bindings. Allow room for later imports when specifying the module interface. See [the composition test](tests/README.md#composition-regression).

Run `python3 .github/scripts/catalogue.py --refresh` and include catalogue.json with the scope. Only derived readiness changes are allowed in that file on a scope PR. Run `./ltp scopes` and obtain independent review. Propose new IDs, changes to planned dependencies and reference updates separately as repository maintenance. Contributions are Apache-2.0. No seed amounts have been assigned.

### Reference testing

The scope contributor supplies the reference binding and coverage plan under the target. Follow the [adapter interface and test budgets](tests/README.md#registering-a-scope). Provide positive, negative and boundary inputs for every registered milestone. For buffer calls, declare [memory effects and a layout probe](tests/README.md#buffer-conformance). Include [expected ABI errors](tests/README.md#expected-abi-errors) for the failure modes in the contract. Prefer upstream known answers and run `./ltp test <target>` before submission. A proof contributor supplies WAT and Rocq proof sources and keeps the scope files fixed. Run `./ltp test <milestone>` on the implementation and include the result alongside proof replay.

### Shared proof steps

Declare `source proof` in verify.conf. Import the modules you need with `From PQAI Require Import Steps Determinacy Termination.` Keep target-specific lemmas in the target.

- [Steps.v](proof/Steps.v) constructs WasmCert reductions and execution traces, including i32 and i64 operations.
- [Determinacy.v](proof/Determinacy.v) uses `step_focus` to constrain possible successors at the first non-value instruction. Check the cases in `allowed` before extending the proof to a new instruction.
- [Termination.v](proof/Termination.v) lifts a unique step into a proof covering every execution. Supply your contract’s termination predicate and step constructor. [FieldK.v](targets/field-k/FieldK.v) uses `native_call`, `local_get_code`, `binop_i64_code` and `returned` for a single-result function. The target must still establish the final state and linking.

### Evolving a proved milestone

1. Freeze the proved ID, statement semantics, theorem type and ordered byte bindings. For a changed obligation, propose a new ID in the same target through catalogue maintenance. Keep both IDs reachable from the entry point.
2. Register and prove the successor alongside the original. Obtain independent review of why the successor implies the old guarantee for its callers. If it cannot, keep the original. Merge and record the main revision where both replay successfully.
3. In a separate maintenance PR, migrate consumers, update the headline, registry, fixtures and catalogue, and remove the old active ID. Append the old ID and its successor to the top-level `retired` object in catalogue.json. Link the overlap revision, proof PRs and original credits. Preserve the historical evidence in Git.
4. CI replays the base and candidate. It requires both proofs on the base and the replacement on the candidate. Retirement mappings are permanent. Never reuse an ID or infer credit for a replacement from a retired proof.
