From Stdlib Require Import List NArith Bool Lia.
From Wasm Require Import datatypes operations opsem.
From PQAI Require Import Steps Determinacy.
Import ListNotations.
Local Open Scope list_scope.

Section Termination.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition configuration :=
  (host_state * store_record * frame * list administrative_instruction)%type.

(* Supply the target's termination predicate with its postcondition already
   fixed. The target proves the final state and supplies its own step rule.
   Both exact-state goals and predicates on the final store work here. *)
Variable finishes : configuration -> Prop.
Hypothesis advance : forall s, (exists t, reduce_tuple s t) ->
  (forall t, reduce_tuple s t -> finishes t) -> finishes s.

(* A configuration with exactly one successor. *)
Lemma forced here next :
  reduce_tuple here next -> (forall t, reduce_tuple here t -> t = next) ->
  finishes next -> finishes here.
Proof.
  intros Hstep Hunique Hnext. apply advance; [now exists next |].
  intros t Ht. now rewrite (Hunique t Ht).
Qed.

Definition running hs s (caller : frame) inner code : configuration :=
  (hs, s, caller, [AI_frame 1 inner [AI_label 1 [] code]]).

Definition straight i := match i with BI_br _ | BI_return => False | _ => True end.

Lemma no_jump code before i after k (hole : lholed k) vs jump :
  focus code = Some (before, AI_basic i, after) -> straight i ->
  const_list vs = true ->
  (exists l, jump = AI_basic (BI_br l)) \/ jump = AI_basic BI_return \/
    (exists a, jump = AI_return_invoke a) ->
  code <> lfill hole (vs ++ [jump]).
Proof.
  intros Hfocus Hi Hvs Hjump ->.
  assert (Hc : is_const jump = false) by
    (destruct Hjump as [[l ->] | [-> | [a ->]]]; reflexivity).
  destruct (focus_jump _ hole vs jump Hvs Hc) as (b & r & a & Hf & Hr).
  rewrite Hfocus in Hf. injection Hf as <- <- <-.
  destruct Hr as [<- | (n & es & j & inner & Hr)]; [| discriminate].
  destruct Hjump as [[l Hj] | [Hj | [a Hj]]]; [| | discriminate];
    injection Hj as ->; exact Hi.
Qed.

(* Lift a deterministic step of the function body through its label and frame. *)
Lemma running_step hs s caller inner code next before i after :
  focus code = Some (before, AI_basic i, after) -> straight i ->
  reduce hs s inner code hs s inner next ->
  (forall hs' s' f' es', reduce hs s inner code hs' s' f' es' ->
     hs' = hs /\ s' = s /\ f' = inner /\ es' = next) ->
  finishes (running hs s caller inner next) ->
  finishes (running hs s caller inner code).
Proof.
  intros Hfocus Hi Hstep Hunique. apply forced.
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

Lemma local_get_code hs s caller inner vs j v tail :
  lookup_N (f_locs inner) j = Some v ->
  finishes (running hs s caller inner (v_to_e_list vs ++ v_to_e v :: tail)) ->
  finishes (running hs s caller inner (v_to_e_list vs ++ AI_basic (BI_local_get j) :: tail)).
Proof.
  intro Hj. eapply running_step with (i := BI_local_get j); [| exact I | |].
  - rewrite focus_values. reflexivity.
  - exact (local_get_step (hs, s) inner j v vs tail Hj).
  - intros hs' s' f' es' Hstep.
    destruct (step_focus _ _ _ _ _ _ _ _ Hstep) as (b & r & a & Hf & Hallowed).
    rewrite focus_values in Hf. cbn in Hf. injection Hf as <- <- <-.
    destruct Hallowed as (-> & -> & -> & v' & Hv & ->).
    rewrite Hj in Hv. injection Hv as <-. now rewrite app_nil_r.
Qed.

Lemma app_two {A} (xs ys : list A) a b c d :
  xs ++ [a; b] = ys ++ [c; d] -> xs = ys /\ a = c /\ b = d.
Proof.
  intro H. assert (Hsplit : (xs ++ [a]) ++ [b] = (ys ++ [c]) ++ [d]) by
    (rewrite <- !app_assoc; exact H).
  apply app_inj_tail in Hsplit as [Hsplit ->]. apply app_inj_tail in Hsplit as [-> ->].
  now split.
Qed.

Lemma binop_i64_code hs s caller inner vs x y op z tail :
  app_binop (Binop_i op) (VAL_int64 x) (VAL_int64 y) = Some (VAL_int64 z) ->
  finishes (running hs s caller inner (v_to_e_list vs ++ i64_value z :: tail)) ->
  finishes (running hs s caller inner
    (v_to_e_list vs ++ i64_value x :: i64_value y :: AI_basic (BI_binop T_i64 (Binop_i op)) :: tail)).
Proof.
  intro Hz. eapply running_step with (i := BI_binop T_i64 (Binop_i op)); [| exact I | |].
  - rewrite focus_values. reflexivity.
  - exact (binop_i64_step (hs, s) inner vs x y op z tail Hz).
  - intros hs' s' f' es' Hstep.
    destruct (step_focus _ _ _ _ _ _ _ _ Hstep) as (b & r & a & Hf & Hallowed).
    rewrite focus_values in Hf. cbn in Hf. injection Hf as <- <- <-.
    destruct Hallowed as (-> & -> & -> & below & v1 & v2 & Hbefore & ->).
    apply app_two in Hbefore as (<- & H1 & H2).
    injection H1 as <-. injection H2 as <-. now rewrite Hz.
Qed.

Lemma value_no_jump v k (hole : lholed k) vs jump :
  const_list vs = true -> is_const jump = false ->
  [v_to_e v] <> lfill hole (vs ++ [jump]).
Proof.
  intros Hvs Hjump Heq. destruct (focus_jump _ hole vs jump Hvs Hjump) as (b & r & a & Hf & _).
  rewrite <- Heq in Hf. cbn in Hf. now rewrite value_is_const in Hf.
Qed.

Lemma value_not_trap v : [v_to_e v] <> [AI_trap].
Proof. destruct v as [n | n | r]; [| | destruct r]; discriminate. Qed.

(* The result leaves the label and then the frame. The caller is untouched. *)
Lemma returned hs s caller inner v :
  ((forall t, ~ reduce_tuple (hs, s, caller, [v_to_e v]) t) ->
    finishes (hs, s, caller, [v_to_e v])) ->
  finishes (running hs s caller inner [v_to_e v]).
Proof.
  intro Hdone. eapply forced with (next := (hs, s, caller, [AI_frame 1 inner [v_to_e v]])).
  - apply r_frame, r_simple, rs_label_const. cbn. now rewrite value_is_const.
  - intros [[[hs' s'] f'] es'] Hframe.
    destruct (step_focus _ _ _ _ _ _ _ _ Hframe) as (b & r & a & Hf & Hallowed).
    cbn in Hf. injection Hf as <- <- <-. cbn [allowed app] in Hallowed.
    destruct Hallowed as [(-> & inner' & body' & Hlabel & ->) |
      (_ & _ & _ & [[Hc _] | [Hc | (k & hole & vs & jump & Hvs & Hjump & Hc)]])].
    + destruct (step_focus _ _ _ _ _ _ _ _ Hlabel) as (b & r & a & Hf & Hallowed).
      cbn in Hf. injection Hf as <- <- <-. cbn [allowed app] in Hallowed.
      destruct Hallowed as [(code' & Hcode & _) |
        (-> & -> & -> & [[_ ->] | [Hc | (k & hole & vs & Hvs & Hc)]])].
      * exfalso. exact (values_stop _ _ _ [v] (_, _, _, _) Hcode).
      * reflexivity.
      * exfalso. exact (value_not_trap _ Hc).
      * exfalso. now apply (value_no_jump v _ hole vs) in Hc.
    + discriminate.
    + discriminate.
    + exfalso.
      assert (Hnot : is_const jump = false) by (destruct Hjump as [-> | [a ->]]; reflexivity).
      destruct (focus_jump _ hole vs jump Hvs Hnot) as (b & r & a & Hf & Hr).
      rewrite <- Hc in Hf. cbn in Hf. injection Hf as <- <- <-.
      destruct Hr as [<- | (n & es & j & hole' & Hr)].
      * destruct Hjump as [Hj | [a Hj]]; discriminate.
      * injection Hr as _ _ Hcode. now apply (value_no_jump v _ hole' vs) in Hcode.
  - eapply forced with (next := (hs, s, caller, [v_to_e v])).
    + apply r_simple, rs_local_const; [cbn; now rewrite value_is_const | reflexivity].
    + intros [[[hs' s'] f'] es'] Hframe.
      destruct (step_focus _ _ _ _ _ _ _ _ Hframe) as (b & r & a & Hf & Hallowed).
      cbn in Hf. injection Hf as <- <- <-. cbn [allowed app] in Hallowed.
      destruct Hallowed as [(_ & inner' & body' & Hbody & _) |
        (-> & -> & -> & [[_ ->] | [Hc | (k & hole & vs & jump & Hvs & Hjump & Hc)]])].
      * exfalso. exact (values_stop _ _ _ [v] (_, _, _, _) Hbody).
      * reflexivity.
      * exfalso. exact (value_not_trap _ Hc).
      * exfalso. apply (value_no_jump v _ hole vs jump) in Hc; [exact Hc | exact Hvs |].
        destruct Hjump as [-> | [a ->]]; reflexivity.
    + apply Hdone. intro t. exact (values_stop hs s caller [v] t).
Qed.

(* The instruction list before a top-level invoke contains exactly its
   arguments. Recover them even when the reduction rule admits a prefix. *)
Lemma invoke_arguments args below actual :
  v_to_e_list args = below ++ v_to_e_list actual ->
  List.length args = List.length actual -> below = [] /\ args = actual.
Proof.
  intros H Hlen. assert (Hnil : below = []).
  { apply (f_equal (@List.length _)) in H. rewrite List.length_app in H.
    unfold v_to_e_list in H. rewrite !List.length_map, Hlen in H.
    destruct below; [reflexivity | simpl in H; lia]. }
  subst below. split; [reflexivity |]. cbn [app] in H.
  clear Hlen. revert actual H. induction args as [| v vs IH]; intros [| w ws] H;
    [reflexivity | discriminate | discriminate |].
  change (v_to_e v :: v_to_e_list vs = v_to_e w :: v_to_e_list ws) in H.
  injection H as He Hs. rewrite (IH ws Hs).
  apply (f_equal e_to_v_opt) in He.
  assert (Hval : forall x, e_to_v_opt (v_to_e x) = Some x).
  { intros [n | n | r]; [| | destruct r]; reflexivity. }
  rewrite !Hval in He. now injection He as ->.
Qed.

(* A native function with any parameters and locals, returning one value. *)
Lemma native_call hs s caller a inst index params result locals defaults body args :
  lookup_N (s_funcs s) a =
    Some (FC_func_native (Tf params [result]) inst (Build_module_func index locals body)) ->
  List.length args = List.length params ->
  default_vals locals = Some defaults ->
  finishes (running hs s caller (Build_frame (args ++ defaults) inst) (to_e_list body)) ->
  finishes (hs, s, caller, v_to_e_list args ++ [AI_invoke a]).
Proof.
  intros Ha Hargs Hdefaults. apply forced.
  - eapply invoke_native_step with (result_types := [result]); eassumption.
  - intros [[[hs' s'] f'] es'] Hstep.
    destruct (step_focus _ _ _ _ _ _ _ _ Hstep) as (b & r & tail & Hf & Hallowed).
    rewrite focus_values in Hf. cbn in Hf. rewrite app_nil_r in Hf.
    injection Hf as <- <- <-.
    destruct (Hallowed _ _ _ _ _ _ Ha) as
      (-> & -> & -> & below & actual & ds & Hbefore & Hlen & Hdef & ->).
    rewrite Hdefaults in Hdef. injection Hdef as <-.
    destruct (invoke_arguments args below actual Hbefore (eq_trans Hargs (eq_sym Hlen)))
      as (-> & <-). reflexivity.
Qed.
End Termination.
