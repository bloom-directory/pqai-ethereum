From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem.
From PQAI Require Import Steps Determinacy Termination.
From Specs Require Import FieldEContract.
Import ListNotations.
Local Open Scope list_scope.
From PQAI Require Import FieldESteps FieldEGuards.

Definition extend := BI_cvtop T_i64 CVO_extend T_i32 (Some SX_U).
Definition eqz32 := BI_testop T_i32 TO_eqz.
Definition long x := VAL_num (VAL_int64 x).

Section Steps.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* Invert both unary instructions at the first non-value, including
   reductions under an arbitrary prefix of stack values. *)
Inductive unary := Widen | IsZero.
Definition opcode op := match op with Widen => extend | IsZero => eqz32 end.
Definition unary_value op x :=
  match op with Widen => long (wasm_extend_u x) | IsZero => word (calc Eq I32.zero x) end.

Ltac expose :=
  repeat first [progress cbn [focus] | rewrite value_is_const];
  cbn [is_const e_to_v_opt focus app].

Lemma unary_focus hs s f es hs' s' f' es' :
  reduce hs s f es hs' s' f' es' ->
  forall b op a, focus es = Some (b, AI_basic (opcode op), a) ->
    hs' = hs /\ s' = s /\ f' = f /\
    exists below x, b = below ++ [i32_value x] /\
      es' = below ++ v_to_e (unary_value op x) :: a.
Proof.
  intro Hstep. induction Hstep; change (@seq.cat) with (@app) in *.
  1: destruct H; change (@seq.cat) with (@app) in *.
  all: try solve [expose; intros ? [] ?; discriminate].
  all: try solve [rewrite focus_const by assumption; expose; intros ? [] ?; discriminate].
  all: try solve [subst; rewrite focus_values; expose; intros ? [] ?; discriminate].
  - expose. intros b [|] a E; [discriminate|]. inversion E; subst.
    repeat split. exists [], c. now split.
  - expose. intros b [|] a E; [|discriminate]. inversion E; subst.
    destruct v; try discriminate. cbn in H1. injection H1 as <-.
    repeat split. eexists [], _. now split.
  - expose. intros b [|] a E; [|discriminate]. inversion E; subst.
    destruct v; discriminate.
  - destruct (focus_base lh [AI_trap]) as (vs & tail & _ & Hfill).
    rewrite Hfill in H0. subst es. rewrite focus_values. discriminate.
  - subst les les'. destruct lh as [vs tail | k vs n cont hole tail];
      cbn [lfill]; change (@seq.cat) with (@app) in *; rewrite focus_values; [|discriminate].
    destruct (step_focus _ _ _ _ _ _ _ _ Hstep) as (p & r & t & Hfocus & _).
    rewrite (focus_tail _ tail _ _ _ Hfocus). intros b op a Hf.
    injection Hf as <- -> <-.
    destruct (IHHstep _ _ _ Hfocus) as (-> & -> & -> & pre & x & -> & ->).
    repeat split. exists (v_to_e_list vs ++ pre), x. now rewrite <- !app_assoc.
Qed.

Lemma unary_code goal hs s caller inner vs op x tail :
  finishes goal (running hs s caller inner
    (v_to_e_list vs ++ v_to_e (unary_value op x) :: tail)) ->
  finishes goal (running hs s caller inner
    (v_to_e_list vs ++ i32_value x :: AI_basic (opcode op) :: tail)).
Proof.
  eapply (running_step _ (step _)) with (i := opcode op); [|destruct op; exact I| |].
  - rewrite focus_values. destruct op; reflexivity.
  - eapply r_label with (lh := LH_base vs tail)
      (es := [i32_value x; AI_basic (opcode op)]) (es' := [v_to_e (unary_value op x)]);
      try reflexivity.
    destruct op; apply r_simple.
    + eapply rs_convert_success; reflexivity.
    + apply rs_testop_i32.
  - intros hs' s' f' es' Hstep.
    assert (F : focus (v_to_e_list vs ++ i32_value x :: AI_basic (opcode op) :: tail) =
      Some (v_to_e_list vs ++ [i32_value x], AI_basic (opcode op), tail))
      by (rewrite focus_values; destruct op; reflexivity).
    destruct (unary_focus _ _ _ _ _ _ _ _ Hstep _ _ _ F) as (-> & -> & -> & pre & y & B & ->).
    apply app_inj_tail in B as [<- V]. injection V as <-. repeat split.
Qed.

Lemma rel64_code goal hs s caller inner vs x y op tail :
  finishes goal (running hs s caller inner (v_to_e_list vs ++
    i32_value (wasm_bool (app_relop (Relop_i op) (VAL_int64 x) (VAL_int64 y))) :: tail)) ->
  finishes goal (running hs s caller inner (v_to_e_list vs ++
    i64_value x :: i64_value y :: AI_basic (BI_relop T_i64 (Relop_i op)) :: tail)).
Proof.
  eapply (running_step _ (step _)) with (i := BI_relop T_i64 (Relop_i op)); [|exact I| |].
  - rewrite focus_values. reflexivity.
  - exact (relop_i64_step (hs,s) inner vs x y op _ tail eq_refl).
  - intros hs' s' f' es' H.
    assert (F : focus (v_to_e_list vs ++ i64_value x :: i64_value y ::
      AI_basic (BI_relop T_i64 (Relop_i op)) :: tail) =
      Some (v_to_e_list vs ++ [i64_value x; i64_value y], AI_basic (BI_relop T_i64 (Relop_i op)), tail))
      by (rewrite focus_values; reflexivity).
    destruct (invert_step _ _ _ _ _ _ _ _ H _ _ _ F I)
      as (pre & pop & push & E & -> & [-> ->] & -> & v & w & -> & ->).
    apply app_two in E as (<- & X & Y). injection X as <-. injection Y as <-. repeat split.
Qed.
(* Adapted from KeccakOps.set_focus and FieldE.changing_step. Only the
   callee frame changes when caching the three exclusive ends. *)
Lemma set_focus hs s f es hs' s' f' es' :
  reduce hs s f es hs' s' f' es' ->
  forall b j a, focus es = Some (b, AI_basic (BI_local_set j), a) ->
    hs' = hs /\ s' = s /\ f_inst f' = f_inst f /\
    exists below v vd, b = below ++ [v_to_e v] /\ es' = below ++ a /\
      f_locs f' = seq.set_nth vd (f_locs f) (N.to_nat j) v.
Proof.
  intro Hstep. induction Hstep; change (@seq.cat) with (@app) in *.
  1: destruct H; change (@seq.cat) with (@app) in *; expose; try discriminate.
  all: try solve [expose; discriminate].
  all: try solve [rewrite focus_const by assumption; expose; discriminate].
  all: try solve [subst; rewrite focus_values; expose; discriminate].
  - destruct (focus_base lh [AI_trap]) as (vs & tail & _ & Hfill).
    rewrite Hfill in H0. subst es. rewrite focus_values. discriminate.
  - expose. intros b j a Hf. injection Hf as <- <- <-.
    repeat split; try assumption. exists [], v, vd. auto.
  - subst les les'. destruct lh as [vs tail | k vs n cont hole tail];
      cbn [lfill]; change (@seq.cat) with (@app) in *; rewrite focus_values; [|discriminate].
    destruct (step_focus _ _ _ _ _ _ _ _ Hstep) as (p & r & t & Hfocus & _).
    rewrite (focus_tail _ tail _ _ _ Hfocus). intros b j a Hf.
    injection Hf as <- -> <-.
    destruct (IHHstep _ _ _ Hfocus) as (-> & -> & Hi & pre & w & d & -> & -> & Hl).
    repeat split; try assumption. exists (v_to_e_list vs ++ pre), w, d.
    now rewrite <- !app_assoc.
Qed.
Lemma changing_local goal updated hs s caller inner code next before i after :
  focus code = Some (before, AI_basic i, after) -> straight i ->
  reduce hs s inner code hs s updated next ->
  (forall hs' s' f' es', reduce hs s inner code hs' s' f' es' ->
     hs' = hs /\ s' = s /\ f' = updated /\ es' = next) ->
  finishes goal (running hs s caller updated next) ->
  finishes goal (running hs s caller inner code).
Proof.
  intros Hfocus Hi Hstep Hunique. apply (forced _ (step _)).
  - now apply wrapper_step.
  - intros [[[hs' s'] f'] es'] Hframe.
    destruct (step_focus _ _ _ _ _ _ _ _ Hframe) as (b & r & a & Hf & Hallowed).
    cbn in Hf. injection Hf as <- <- <-. cbn [allowed app] in Hallowed.
    destruct Hallowed as [(-> & inner' & body' & Hlabel & ->) |
      (_ & _ & _ & [[Hc _] | [Hc | (k & hole & vs & jump & Hvs & Hjump & Hc)]])].
    + destruct (step_focus _ _ _ _ _ _ _ _ Hlabel) as (b & r & a & Hf & Hallowed).
      cbn in Hf. injection Hf as <- <- <-. cbn [allowed app] in Hallowed.
      destruct Hallowed as [(code' & Hcode & ->) |
        (_ & _ & _ & [[Hc _] | [Hc | (k & hole & vs & Hvs & Hc)]])].
      * destruct (Hunique _ _ _ _ Hcode) as (-> & -> & -> & ->). reflexivity.
      * exfalso. clear - Hfocus Hc. revert before Hfocus. induction code as [| e code IH]; [discriminate |].
        cbn in Hc. apply andb_prop in Hc as [He Hc]. cbn. rewrite He.
        destruct (focus code) as [[[b r] a] |]; [| discriminate].
        intros before H; injection H as <- -> ->. exact (IH Hc _ eq_refl).
      * subst code. discriminate.
      * exfalso. eapply no_jump; [exact Hfocus | exact Hi | exact Hvs | | exact Hc]. eauto.
    + discriminate.
    + discriminate.
    + exfalso.
      assert (Hnot : is_const jump = false) by (destruct Hjump as [-> | [a ->]]; reflexivity).
      destruct (focus_jump _ hole vs jump Hvs Hnot) as (b & r & a & Hf & Hr).
      rewrite <- Hc in Hf. cbn in Hf. injection Hf as <- <- <-.
      destruct Hr as [<- | (n & es & j & hole' & Hr)].
      * destruct Hjump as [Hj | [a Hj]]; discriminate.
      * injection Hr as _ _ Hcode.
        eapply no_jump; [exact Hfocus | exact Hi | exact Hvs | right; exact Hjump | exact Hcode].
Qed.
Lemma set_code goal hs s caller inner updated vs j w tail :
  f_inst updated = f_inst inner ->
  N.to_nat j < List.length (f_locs inner) ->
  (forall d, f_locs updated = seq.set_nth d (f_locs inner) (N.to_nat j) (long w)) ->
  finishes goal (running hs s caller updated (v_to_e_list vs ++ tail)) ->
  finishes goal (running hs s caller inner
    (v_to_e_list vs ++ i64_value w :: AI_basic (BI_local_set j) :: tail)).
Proof.
  intros Hi Hj Hl. eapply changing_local with (i := BI_local_set j); [|exact I| |].
  - rewrite focus_values. reflexivity.
  - exact (local_set_step (hs,s) inner updated j (long w) (long w) vs tail Hi Hj (Hl _)).
  - intros hs' s' f' es' Hstep.
    assert (Hf : focus (v_to_e_list vs ++ i64_value w :: AI_basic (BI_local_set j) :: tail) =
      Some (v_to_e_list vs ++ [i64_value w], AI_basic (BI_local_set j), tail))
      by (rewrite focus_values; reflexivity).
    destruct (set_focus _ _ _ _ _ _ _ _ Hstep _ _ _ Hf)
      as (-> & -> & Hinst & below & v & d & Hb & -> & Hlocs).
    apply app_inj_tail in Hb as [<- Hv].
    assert (v = long w) by (destruct v as [n|n|r]; [now injection Hv as <-|discriminate|destruct r; discriminate]).
    subst v. specialize (Hl d). destruct f', updated. cbn in *. repeat split; congruence.
Qed.
End Steps.
