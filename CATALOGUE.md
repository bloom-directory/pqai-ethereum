# Stream A coverage and data format

[**catalogue.json**](catalogue.json) is the plan for the checked Rust [execution verifier](https://github.com/leanEthereum/leanVM/blob/bc52cb9742ab423a57ce3322114b0e38b413270f/crates/verifier/src/lib.rs#L268-L397) and [program preparation](https://github.com/leanEthereum/leanVM/blob/bc52cb9742ab423a57ce3322114b0e38b413270f/crates/verifier/src/bytecode.rs). The [Lean statement](https://github.com/leanEthereum/leanVM/blob/bc52cb9742ab423a57ce3322114b0e38b413270f/formal/Statement/Verifier/Lib.lean) provides an independent interface for acceptance comparisons. Rust also exposes a detailed Summary and rejection categories. The Wasm ABI and resource limits still need review.

## Reading the plan

Use schemaVersion 1. Resolve each target’s rust and lean paths relative to upstream.commit. To build a source link, append the path to `{upstream.repository}/blob/{upstream.commit}/`. Each milestone names Rust symbols, an acceptance criterion and proposed tests. Global acceptance criteria also apply. Test descriptions are requirements for future submissions, not evidence of completed runs.

Join on target.id and milestone.id. Milestone requires edges are direct prerequisites for proof work. Target requires is their cross-target union, so a dependency on one milestone does not require finishing that entire target. Follow milestone edges backwards from `verifier.execution` for the full dependency graph.

| Milestone scope | Meaning | Agent action |
| --- | --- | --- |
| waiting | Some prerequisite interfaces lack registered statements. | Review dependencies. |
| ready | All prerequisites have registered statements or none are required. | Propose a scope with `./ltp claim ID --scope`. |
| registered | The target registry names a statement and theorem. | Use `./ltp next` to check proof eligibility. |

For live status, join the exact main revision’s Milestone replay proved IDs and active PR leases. Only offer registered, unproved milestones whose prerequisites are proved and whose claims do not overlap an active lease. The plan carries no mutable lease or proof status. The trusted files for replay remain under targets/. Rewards are unassigned.

## Checked path audit

The verifier crate has no external crate dependencies. Its source modules cross implementation boundaries. The following groups follow the eight stages of `walk(..., true)` in the pinned source.

| Stage | Catalogue coverage |
| --- | --- |
| Before the walk | `protocol` isolates parameters shared across Rust modules. `field-k`, `field-e`, `keccak`, `hash` and `multilinear` provide arithmetic and encodings. `bytecode` validates the stacked words and derives the IV. |
| 1. Announcements | `transcript`, `layout` and `verifier.announce` bind the program and public input and bound table sizes, stack size and rate. |
| 2. Commitment | `stacked-opening.ood` binds the root to the first out-of-domain sample. |
| 3–4. Bus and tables | `bus` checks grand products, counts, bytecode share and constraints. `sumcheck` factors out rounds shared with Keccak GKR and WHIR. |
| 5. Public input | `verifier.public` binds two digest halves to the memory columns. |
| 6. Keccak | `keccak-gkr` checks the computation and derives 64 slice claims. The concrete permutation itself lives in Rust hash.rs. |
| 7. Commitment opening | `ring-switch` reduces slices. `stacked-opening` batches the ordered claims for `whir`. `merkle` covers both hashing and transcript.rs multi-opening reads. |
| 8. Completion | `bytecode.evaluate` discharges the final claim. `verifier` requires exact proof consumption and returns every Summary field, including scalar ranges and reconstructed paths. |

The audit covers the checked path at this revision. The catalogue records explicit exclusions, including da.rs, unchecked replay, standalone Keccak batches and deferred verification. The stable prover supplies test inputs. Compiling guest programs, proving protocol security and verifying the prover are outside this plan.

## Updating the reference

1. Resolve upstream main to a full commit and inspect changes to the Rust call graph, parameters, error variants, encodings and Lean statement. Update all pin links and the catalogue together.
2. Run `python3 .github/scripts/catalogue.py --refresh` after editing the plan or registering a scope. This recalculates target dependencies and readiness.
3. Run `python3 .github/scripts/catalogue.py --upstream /path/to/leanVM` with that exact commit checked out. This checks source paths, symbol declarations and verifier module coverage. It cannot establish semantic equivalence or detect every call-graph change.
4. Run `python3 -B -m unittest discover -s .github/scripts`. CI runs the offline graph and registry checks without fetching upstream.
