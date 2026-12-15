From Stdlib Require Import List Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem.
From Specs Require Import LinkSpec.
From PQAI Require Import Steps.
Import ListNotations.

Lemma constant_runs : calls.
Proof.
  intros h m r s addr inst H hs caller.
  eapply invoke_native with (args := []) (defaults := []) (results := [VAL_num seven])
      (final := Build_frame [] inst).
  - exact H.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - apply rt_refl.
Qed.
