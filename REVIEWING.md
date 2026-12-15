# Reviewing Stream A

**Scope review.** A reviewer independent of the proof author should derive the result from the pinned protocol and compare it with SPEC.md, fixtures and Contract.v. Check bit order, ABI types, valid inputs, failure cases, host effects, termination and resource assumptions. Try a wrong constant, a trap, a missing export, an impossible linking premise and an incorrect alternative execution. Identify which clause excludes each. Require a witness for linking. Record any disagreement before merging.

**Proof review.** Match the claimed ID to the registered statement. Run the fixtures, replay and acceptance commands in CONTRIBUTING.md against current main. Check the assembled hash, the exact theorem type, every transitive assumption against the allowlist, and preservation of prior milestones. Confirm the proof uses decoded bytes from the supplied artifact. Reject a weakened specification or an example-only argument. Check attribution and record replay time.

**Release review.** A scope-only replay leaves the milestone open. Only credit the proved IDs in a successful replay for the exact merged revision. Record limitations of the runtime, loader, dependency pins and reference comparisons. Escalate changes to checker code or the assumption allowlist for separate maintainer review.
