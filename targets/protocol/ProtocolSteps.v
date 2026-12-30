From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem.
From PQAI Require Import Steps Determinacy Termination.
From Specs Require Import ProtocolContract.
Import ListNotations.
Local Open Scope list_scope.

(* Additional one-step inversions for the instructions used by the codec.
   As in PQAI.Determinacy we constrain only the first non-value. *)
Definition num v := AI_basic (BI_const_num v).
Definition br := AI_basic (BI_br 0%N).
Definition offset (x : I32.int) := Z.to_N (I32.unsigned x).

Section Inversion.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* pop and push describe just the operands and results of the redex.
   invert_step separates them from the unchanged stack prefix and tail. *)
Definition effect (hs : host_state) (s : store_record) (f : frame) redex
    (hs' : host_state) (s' : store_record) (f' : frame)
    (pop push : list administrative_instruction) : Prop :=
  (match redex with AI_label _ _ _ => True | _ => hs' = hs /\ f' = f end) /\
  match redex with
  | AI_basic (BI_relop _ op) =>
      s' = s /\ exists x y, pop = [num x; num y] /\
        push = [i32_value (wasm_bool (app_relop op x y))]
  | AI_basic (BI_br_if j) =>
      s' = s /\ exists x, pop = [i32_value x] /\
        ((x = I32.zero /\ push = []) \/ (x <> I32.zero /\ push = [AI_basic (BI_br j)]))
  | AI_basic BI_drop =>
      s' = s /\ exists v, pop = [v_to_e v] /\ push = []
  | AI_basic (BI_br _) => False
  | AI_basic (BI_load t None arg) =>
      s' = s /\ exists x m, pop = [i32_value x] /\ smem s (f_inst f) = Some m /\
        push = [match load m (offset x) (memarg_offset arg) (tnum_length t) with
                | Some bs => num (wasm_deserialise bs t) | None => AI_trap end]
  | AI_basic (BI_store t None arg) =>
      exists x v, pop = [i32_value x; num v] /\
        match smem_store s (f_inst f) (offset x) (memarg_offset arg) v t with
        | Some t' => s' = t' /\ push = []
        | None => s' = s /\ push = [AI_trap]
        end
  | AI_basic (BI_store t (Some tp) arg) =>
      exists x v, pop = [i32_value x; num v] /\
        match smem_store_packed s (f_inst f) (offset x) (memarg_offset arg) v tp with
        | Some t' => s' = t' /\ push = []
        | None => s' = s /\ push = [AI_trap]
        end
  | AI_label n cont body =>
      (exists body', reduce hs s f body hs' s' f' body') \/
      const_list body = true \/ body = [AI_trap] \/
      (hs' = hs /\ f' = f /\ s' = s /\ pop = [] /\ exists k (hole : lholed k) vs,
        const_list vs = true /\ List.length vs = n /\
        body = lfill hole (vs ++ [AI_basic (BI_br (N.of_nat k))]) /\ push = vs ++ cont)
  | _ => True
  end.

Definition tracked redex :=
  match redex with
  | AI_basic (BI_relop _ _ | BI_br_if _ | BI_drop | BI_br _ |
              BI_load _ None _ | BI_store _ _ _) | AI_label _ _ _ => True
  | _ => False
  end.

Ltac expose :=
  repeat first [progress cbn [focus] | rewrite value_is_const];
  cbn [is_const e_to_v_opt focus app].

Lemma invert_step hs s f es hs' s' f' es' :
  reduce hs s f es hs' s' f' es' ->
  forall b r a, focus es = Some (b,r,a) -> tracked r ->
  exists pre pop push, b = pre ++ pop /\ es' = pre ++ push ++ a /\
    effect hs s f r hs' s' f' pop push.
Proof.
  intro Hstep. induction Hstep; change (@seq.cat) with (@app) in *.
  1: destruct H; change (@seq.cat) with (@app) in *.
  all: try solve [expose; intros ? ? ? E; injection E as <- <- <-; contradiction].
  all: try solve [subst; rewrite focus_values; expose; intros ? ? ? E; injection E as <- <- <-; contradiction].
  all: try solve [rewrite focus_const by assumption; expose; intros ? ? ? E; injection E as <- <- <-; contradiction].
  8: { destruct (focus_base lh [AI_trap]) as (vs & tail & _ & Hfill).
       rewrite Hfill in H0. subst es. rewrite focus_values.
       intros ? ? ? E; injection E as <- <- <-; contradiction. }
  all: try (expose; intros p r a E _; injection E as <- <- <-;
    match goal with
    | |- exists _ _ _, ?pop = _ /\ ?push = _ /\ _ =>
      exists [], pop, push; split; [reflexivity|]; split; [now rewrite app_nil_r|];
      split; [auto|]; cbn [effect]
    end).
  - split; [reflexivity|]. exists v1,v2. auto.
  - split; [reflexivity|]. exists v. auto.
  - now right; left.
  - now right; right; left.
  - right; right; right. repeat split. exists i, lh, vs. auto.
  - split; [reflexivity|]. exists n. split; [reflexivity|]. now left.
  - split; [reflexivity|]. exists n. split; [reflexivity|]. now right.
  - split; [reflexivity|]. exists k,m. repeat split; auto. change (offset k) with (Wasm_int.N_of_uint i32m k). now rewrite H0.
  - split; [reflexivity|]. exists k,m. repeat split; auto. change (offset k) with (Wasm_int.N_of_uint i32m k). now rewrite H0.
  - exists k,v. split; [reflexivity|]. change (offset k) with (Wasm_int.N_of_uint i32m k). now rewrite H.
  - exists k,v. split; [reflexivity|]. change (offset k) with (Wasm_int.N_of_uint i32m k). now rewrite H.
  - exists k,v. split; [reflexivity|]. change (offset k) with (Wasm_int.N_of_uint i32m k). now rewrite H.
  - exists k,v. split; [reflexivity|]. change (offset k) with (Wasm_int.N_of_uint i32m k). now rewrite H.
  - subst les les'. destruct lh as [vs tail | j vs n cont hole tail]; cbn [lfill];
      change (@seq.cat) with (@app) in *; rewrite focus_values.
    + destruct (step_focus _ _ _ _ _ _ _ _ Hstep) as (p & r & t & Hfocus & _).
      rewrite (focus_tail _ tail _ _ _ Hfocus). intros b red a E T.
      injection E as <- <- <-.
      destruct (IHHstep _ _ _ Hfocus T) as (pre & pop & push & -> & -> & H).
      exists (v_to_e_list vs ++ pre), pop, push. now rewrite <- !app_assoc.
    + intros b r a E _. injection E as <- <- <-.
      exists (v_to_e_list vs), [], [AI_label n cont (lfill hole es')].
      repeat split. left. exists (lfill hole es').
      eapply r_label; [exact Hstep|reflexivity|reflexivity].
Qed.
End Inversion.
