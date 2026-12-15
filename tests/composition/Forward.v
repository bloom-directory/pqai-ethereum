From Stdlib Require Import List NArith Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem.
From PQAI Require Import Steps Provider.
Import ListNotations.
Local Open Scope N_scope.

Theorem forward_ok : LinkSpec.compose consumer_bytes provider_bytes.
Proof.
  split; [vm_compute; reflexivity |].
  split; [exact value_ok |].
  intros h m r mem hs caller.
  pose (inst := instance7 [0;1;2]).
  eapply invoke_native with (args := []) (defaults := []) (results := [VAL_num seven])
      (inst := inst) (index := 0) (locals := []) (code := [BI_call 0])
      (params := []) (result_types := [T_num T_i32]) (final := Build_frame [] inst).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - eapply rt_trans with (y := (hs, linked_store mem, Build_frame [] inst, [AI_invoke 0])).
    + apply rt_step. apply r_call. reflexivity.
    + destruct value_ok as [_ H].
      exact (H h m r (linked_store mem) 0 (instance7 [0]) eq_refl hs (Build_frame [] inst)).
Qed.
