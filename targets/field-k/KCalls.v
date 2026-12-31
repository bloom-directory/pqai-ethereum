(* Adapted from KeccakOps and KeccakIO in #34 for the one-result K functions. *)
From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From PQAI Require Import Steps Determinacy Termination.
From Specs Require Import FieldKContract.
Import ListNotations.
Local Open Scope list_scope.

(* The callee runs one frame deeper than the exported function. Lift unique
   straight-line steps through either wrapper, including a caller tail. *)
Definition safe r :=
  match r with
  | AI_basic i => straight i
  | AI_invoke _ | AI_frame _ _ _ => True
  | _ => False
  end.

Lemma no_escape code before r after k (hole : lholed k) vs jump :
  focus code = Some (before,r,after) -> safe r ->
  const_list vs = true ->
  (exists l, jump = AI_basic (BI_br l)) \/ jump = AI_basic BI_return \/
    (exists a, jump = AI_return_invoke a) ->
  code <> lfill hole (vs ++ [jump]).
Proof.
  intros F S V J ->.
  assert (N : is_const jump = false) by
    (destruct J as [[l ->]|[->|[a ->]]]; reflexivity).
  destruct (focus_jump _ hole vs jump V N) as (b & t & a & H & R).
  rewrite F in H. injection H as <- <- <-.
  destruct R as [<-|(? & ? & ? & ? & ->)]; [|contradiction].
  destruct J as [[l ->]|[->|[x ->]]]; contradiction.
Qed.

Definition wrap n f code := AI_frame n f [AI_label n [] code].

Section Ops.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition unique hs s f code t g next :=
  forall hs' s' f' es', reduce hs s f code hs' s' f' es' ->
     hs' = hs /\ s' = t /\ f' = g /\ es' = next.

Lemma wrap_unique hs s t caller inner updated code next n tail before i after :
  focus code = Some (before,i,after) -> safe i ->
  unique hs s inner code t updated next ->
  unique hs s caller (wrap n inner code :: tail) t caller (wrap n updated next :: tail).
Proof.
  intros Hfocus Hi Hunique hs' s' f' es' Hframe.
    destruct (step_focus _ _ _ _ _ _ _ _ Hframe) as (b & r & a & Hf & Hallowed).
    cbn in Hf. injection Hf as <- <- <-. cbn [allowed app] in Hallowed.
    destruct Hallowed as [(-> & inner' & body' & Hlabel & ->) |
      (_ & _ & _ & [[Hc _] | [Hc | (k & hole & vs & jump & Hvs & Hjump & Hc)]])].
    + destruct (step_focus _ _ _ _ _ _ _ _ Hlabel) as (b & r & a & Hf & Hallowed).
      cbn in Hf. injection Hf as <- <- <-. cbn [allowed app] in Hallowed.
      destruct Hallowed as [(code' & Hcode & ->) |
        (_ & _ & _ & [[Hc _] | [Hc | (k & hole & vs & Hvs & Hc)]])].
      * destruct (Hunique _ _ _ _ Hcode) as (-> & -> & -> & ->). repeat split.
      * exfalso. clear - Hfocus Hc. revert before Hfocus. induction code as [| e code IH]; [discriminate |].
        cbn in Hc. apply andb_prop in Hc as [He Hc]. cbn. rewrite He.
        destruct (focus code) as [[[b r] a] |]; [| discriminate].
        intros before H; injection H as <- -> ->. exact (IH Hc _ eq_refl).
      * subst code. cbn in Hfocus. injection Hfocus as <- <- <-. contradiction.
      * exfalso. eapply no_escape; [exact Hfocus | exact Hi | exact Hvs | | exact Hc]. eauto.
    + discriminate.
    + discriminate.
    + exfalso.
      assert (Hnot : is_const jump = false) by (destruct Hjump as [-> | [a ->]]; reflexivity).
      destruct (focus_jump _ hole vs jump Hvs Hnot) as (b & r & a & Hf & Hr).
      rewrite <- Hc in Hf. cbn in Hf. injection Hf as <- <- <-.
      destruct Hr as [<- | (arity & es & j & hole' & Hr)].
      * destruct Hjump as [Hj | [a Hj]]; discriminate.
      * injection Hr as _ _ Hcode.
        eapply no_escape; [exact Hfocus | exact Hi | exact Hvs | right; exact Hjump | exact Hcode].
Qed.

Definition progresses hs s (K : frame -> list administrative_instruction -> Prop) :=
  forall inner updated code next before i after,
    focus code = Some (before,i,after) -> safe i ->
    reduce hs s inner code hs s updated next ->
    unique hs s inner code s updated next ->
    K updated next -> K inner code.

Lemma outer_step goal hs s t caller inner updated code next before i after :
  focus code = Some (before,i,after) -> safe i ->
  reduce hs s inner code hs t updated next ->
  unique hs s inner code t updated next ->
  finishes goal (running hs t caller updated next) ->
  finishes goal (running hs s caller inner code).
Proof.
  intros F S R U. apply (forced _ (step _)).
  - now apply wrapper_step.
  - intros [[[h st] f] es] H.
    destruct (wrap_unique _ _ _ caller _ _ _ _ 1 [] _ _ _ F S U _ _ _ _ H)
      as (-> & -> & -> & ->). reflexivity.
Qed.

Lemma outer_progress goal hs s caller :
  progresses hs s (fun f code => finishes goal (running hs s caller f code)).
Proof. intros f g code next b i a F T R U. exact (outer_step goal hs s s caller f g code next b i a F T R U). Qed.

Lemma nested_progress goal hs s caller outer n tail :
  progresses hs s (fun f code =>
    finishes goal (running hs s caller outer (wrap n f code :: tail))).
Proof.
  intros f g code next b i a F T R U.
  eapply outer_step with (i := wrap n f code); [reflexivity|exact I| |].
  - eapply r_label with (lh := LH_base [] tail)
      (es := [wrap n f code]) (es' := [wrap n g next]); try reflexivity.
    now apply wrapper_step.
  - exact (wrap_unique _ _ _ outer _ _ _ _ n tail _ _ _ F T U).
Qed.
Ltac find_focus :=
  repeat first [progress cbn [focus] | rewrite value_is_const];
  cbn [is_const e_to_v_opt focus app].

(* A local.set is the only instruction here that changes the inner frame. *)
Lemma set_focus hs s f es hs' s' f' es' :
  reduce hs s f es hs' s' f' es' ->
  forall b j a, focus es = Some (b, AI_basic (BI_local_set j), a) ->
    hs' = hs /\ s' = s /\ f_inst f' = f_inst f /\
    exists below v vd, b = below ++ [v_to_e v] /\ es' = below ++ a /\
      f_locs f' = seq.set_nth vd (f_locs f) (N.to_nat j) v.
Proof.
  intro Hstep. induction Hstep; change (@seq.cat) with (@app) in *.
  1: destruct H; change (@seq.cat) with (@app) in *; find_focus; try discriminate.
  all: try solve [find_focus; discriminate].
  all: try solve [rewrite focus_const by assumption; find_focus; discriminate].
  all: try solve [subst; rewrite focus_values; find_focus; discriminate].
  - destruct (focus_base lh [AI_trap]) as (vs & tail & _ & Hfill).
    rewrite Hfill in H0. subst es. rewrite focus_values. discriminate.
  - find_focus. intros b j a Hf. injection Hf as <- <- <-.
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

Section Code.
Variable hs : host_state.
Variable s : store_record.
Variable K : frame -> list administrative_instruction -> Prop.
Hypothesis advance : progresses hs s K.
Lemma get_step inner vs j v tail :
  lookup_N (f_locs inner) j = Some v ->
  K inner (v_to_e_list vs ++ v_to_e v :: tail) ->
  K inner (v_to_e_list vs ++ AI_basic (BI_local_get j) :: tail).
Proof.
  intro Hj. eapply advance with (i := AI_basic (BI_local_get j)); [| exact I | |].
  - rewrite focus_values. reflexivity.
  - exact (local_get_step (hs, s) inner j v vs tail Hj).
  - intros hs' s' f' es' Hstep.
    destruct (step_focus _ _ _ _ _ _ _ _ Hstep) as (b & r & a & Hf & Hallowed).
    rewrite focus_values in Hf. cbn in Hf. injection Hf as <- <- <-.
    destruct Hallowed as (-> & -> & -> & v' & Hv & ->).
    rewrite Hj in Hv. injection Hv as <-. now rewrite app_nil_r.
Qed.

Lemma bin_step inner vs x y op z tail :
  app_binop (Binop_i op) (VAL_int64 x) (VAL_int64 y) = Some (VAL_int64 z) ->
  K inner (v_to_e_list vs ++ i64_value z :: tail) ->
  K inner
    (v_to_e_list vs ++ i64_value x :: i64_value y :: AI_basic (BI_binop T_i64 (Binop_i op)) :: tail).
Proof.
  intro Hz. eapply advance with (i := AI_basic (BI_binop T_i64 (Binop_i op))); [| exact I | |].
  - rewrite focus_values. reflexivity.
  - exact (binop_i64_step (hs, s) inner vs x y op z tail Hz).
  - intros hs' s' f' es' Hstep.
    destruct (step_focus _ _ _ _ _ _ _ _ Hstep) as (b & r & a & Hf & Hallowed).
    rewrite focus_values in Hf. cbn in Hf. injection Hf as <- <- <-.
    destruct Hallowed as (-> & -> & -> & below & v1 & v2 & Hbefore & ->).
    apply app_two in Hbefore as (<- & H1 & H2).
    injection H1 as <-. injection H2 as <-. now rewrite Hz.
Qed.

Lemma set_step inner updated vs j w tail :
  f_inst updated = f_inst inner ->
  N.to_nat j < List.length (f_locs inner) ->
  (forall d, f_locs updated = seq.set_nth d (f_locs inner) (N.to_nat j) (word w)) ->
  K updated (v_to_e_list vs ++ tail) ->
  K inner
    (v_to_e_list vs ++ i64_value w :: AI_basic (BI_local_set j) :: tail).
Proof.
  intros Hi Hj Hl. eapply advance with (i := AI_basic (BI_local_set j)); [|exact I| |].
  - rewrite focus_values. reflexivity.
  - exact (local_set_step (hs,s) inner updated j (word w) (word w) vs tail Hi Hj (Hl _)).
  - intros hs' s' f' es' Hstep.
    assert (Hf : focus (v_to_e_list vs ++ i64_value w :: AI_basic (BI_local_set j) :: tail) =
      Some (v_to_e_list vs ++ [i64_value w], AI_basic (BI_local_set j), tail))
      by (rewrite focus_values; reflexivity).
    destruct (set_focus _ _ _ _ _ _ _ _ Hstep _ _ _ Hf)
      as (-> & -> & Hinst & below & v & d & Hb & -> & Hlocs).
    apply app_inj_tail in Hb as [<- Hv].
    assert (v = word w) by (destruct v as [n|n|r]; [now injection Hv as <-|discriminate|destruct r; discriminate]).
    subst v. specialize (Hl d). destruct f', updated. cbn in *. repeat split; congruence.
Qed.
End Code.
End Ops.
(* As in Termination.returned, retaining all results and the caller tail. *)
Lemma values_no_jump xs k (hole : lholed k) vs jump :
  const_list vs = true -> is_const jump = false ->
  v_to_e_list xs <> lfill hole (vs ++ [jump]).
Proof.
  intros V J E. destruct (focus_jump _ hole vs jump V J) as (b & r & a & F & _).
  rewrite <- E, <- (app_nil_r (v_to_e_list xs)), focus_values in F. discriminate.
Qed.
Lemma values_not_trap xs : v_to_e_list xs <> [AI_trap].
Proof. intro E. pose proof (const_list_values xs) as H. rewrite E in H. discriminate. Qed.

Section Nested.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Lemma resume goal hs s caller outer inner xs tail n :
  List.length xs = n ->
  finishes goal (running hs s caller outer (v_to_e_list xs ++ tail)) ->
  finishes goal (running hs s caller outer (wrap n inner (v_to_e_list xs) :: tail)).
Proof.
  intro L.
  intro Hdone.
  eapply outer_step with (i := wrap n inner (v_to_e_list xs))
    (next := AI_frame n inner (v_to_e_list xs) :: tail) (updated := outer) (t := s);
    [reflexivity|exact I| | |].
  - eapply r_label with (lh := LH_base [] tail)
      (es := [wrap n inner (v_to_e_list xs)]) (es' := [AI_frame n inner (v_to_e_list xs)]);
      try reflexivity. apply r_frame, r_simple, rs_label_const, const_list_values.
  - intros hs' s' f' es' Hframe.
    destruct (step_focus _ _ _ _ _ _ _ _ Hframe) as (b & r & a & Hf & Hallowed).
    cbn in Hf. injection Hf as <- <- <-. cbn [allowed app] in Hallowed.
    destruct Hallowed as [(-> & inner' & body' & Hlabel & ->) |
      (_ & _ & _ & [[Hc _] | [Hc | (k & hole & vs & jump & Hvs & Hjump & Hc)]])].
    + destruct (step_focus _ _ _ _ _ _ _ _ Hlabel) as (b & r & a & Hf & Hallowed).
      cbn in Hf. injection Hf as <- <- <-. cbn [allowed app] in Hallowed.
      destruct Hallowed as [(code' & Hcode & _) |
        (-> & -> & -> & [[_ ->] | [Hc | (k & hole & vs & Hvs & Hc)]])].
      * exfalso. exact (values_stop _ _ _ xs (_, _, _, _) Hcode).
      * try rewrite app_nil_r. repeat split.
      * exfalso. exact (values_not_trap _ Hc).
      * exfalso. now apply (values_no_jump xs _ hole vs) in Hc.
    + discriminate.
    + discriminate.
    + exfalso.
      assert (Hnot : is_const jump = false) by (destruct Hjump as [-> | [a ->]]; reflexivity).
      destruct (focus_jump _ hole vs jump Hvs Hnot) as (b & r & a & Hf & Hr).
      rewrite <- Hc in Hf. cbn in Hf. injection Hf as <- <- <-.
      destruct Hr as [<- | (arity & es & j & hole' & Hr)].
      * destruct Hjump as [Hj | [a Hj]]; discriminate.
      * injection Hr as _ _ Hcode. now apply (values_no_jump xs _ hole' vs) in Hcode.
  - eapply outer_step with (i := AI_frame n inner (v_to_e_list xs))
      (next := v_to_e_list xs ++ tail) (updated := outer) (t := s);
      [reflexivity|exact I| | |exact Hdone].
    + eapply r_label with (lh := LH_base [] tail)
        (es := [AI_frame n inner (v_to_e_list xs)]) (es' := v_to_e_list xs);
        try reflexivity. apply r_simple, rs_local_const; [apply const_list_values|].
      unfold v_to_e_list. now rewrite length_map.
    + intros hs' s' f' es' Hframe.
      destruct (step_focus _ _ _ _ _ _ _ _ Hframe) as (b & r & a & Hf & Hallowed).
      cbn in Hf. injection Hf as <- <- <-. cbn [allowed app] in Hallowed.
      destruct Hallowed as [(_ & inner' & body' & Hbody & _) |
        (-> & -> & -> & [[_ ->] | [Hc | (k & hole & vs & jump & Hvs & Hjump & Hc)]])].
      * exfalso. exact (values_stop _ _ _ xs (_, _, _, _) Hbody).
      * try rewrite app_nil_r. repeat split.
      * exfalso. exact (values_not_trap _ Hc).
      * exfalso. apply (values_no_jump xs _ hole vs jump) in Hc; [exact Hc | exact Hvs |].
        destruct Hjump as [-> | [a ->]]; reflexivity.
Qed.

Ltac find_focus :=
  repeat first [progress cbn [focus] | rewrite value_is_const];
  cbn [is_const e_to_v_opt focus app].
Lemma call_focus hs s f es hs' s' f' es' :
  reduce hs s f es hs' s' f' es' ->
  forall b j a, focus es = Some (b, AI_basic (BI_call j), a) ->
    hs' = hs /\ s' = s /\ f' = f /\ exists addr,
    lookup_N (inst_funcs (f_inst f)) j = Some addr /\ es' = b ++ AI_invoke addr :: a.
Proof.
  intro Hstep. induction Hstep; change (@seq.cat) with (@app) in *.
  1: destruct H; change (@seq.cat) with (@app) in *; find_focus; try discriminate.
  all: try solve [find_focus; discriminate].
  all: try solve [rewrite focus_const by assumption; find_focus; discriminate].
  all: try solve [subst; rewrite focus_values; find_focus; discriminate].
  - destruct (focus_base lh [AI_trap]) as (vs & tail & _ & Hfill).
    rewrite Hfill in H0. subst es. rewrite focus_values. discriminate.
  - find_focus. intros b j tail0 Hf. injection Hf as <- <- <-.
    repeat split. exists a. auto.
  - subst les les'. destruct lh as [vs tail | k vs n cont hole tail];
      cbn [lfill]; change (@seq.cat) with (@app) in *; rewrite focus_values; [|discriminate].
    destruct (step_focus _ _ _ _ _ _ _ _ Hstep) as (p & r & t & Hfocus & _).
    rewrite (focus_tail _ tail _ _ _ Hfocus). intros b j tail0 Hf.
    injection Hf as <- -> <-.
    destruct (IHHstep _ _ _ Hfocus) as (-> & -> & -> & addr & Haddr & ->).
    repeat split. exists addr. split; [exact Haddr|]. now rewrite <- !app_assoc.
Qed.

Lemma begin_call goal hs s caller outer addr inst args tail idx ty params locals body defaults :
  lookup_N (inst_funcs (f_inst outer)) idx = Some addr ->
  lookup_N (s_funcs s) addr =
    Some (FC_func_native (Tf params [T_num T_i64]) inst (Build_module_func ty locals body)) ->
  List.length args = List.length params ->
  default_vals locals = Some defaults ->
  finishes goal (running hs s caller outer
    (wrap 1 (Build_frame (args ++ defaults) inst) (to_e_list body) :: tail)) ->
  finishes goal (running hs s caller outer
    (v_to_e_list args ++ AI_basic (BI_call idx) :: tail)).
Proof.
  intros A F L D0 H.
  eapply outer_step with (i := AI_basic (BI_call idx)) (updated := outer) (t := s)
    (next := v_to_e_list args ++ AI_invoke addr :: tail); [|exact I| | |].
  - rewrite focus_values. reflexivity.
  - eapply r_label with (lh := LH_base args tail) (es := [AI_basic (BI_call idx)])
      (es' := [AI_invoke addr]); try reflexivity. now apply r_call.
  - intros h t g es R.
    assert (E : focus (v_to_e_list args ++ AI_basic (BI_call idx) :: tail) =
      Some (v_to_e_list args ++ [],AI_basic (BI_call idx),tail))
      by (rewrite focus_values; reflexivity).
    destruct (call_focus _ _ _ _ _ _ _ _ R _ _ _ E)
      as (-> & -> & -> & a & J & ->).
    rewrite A in J. injection J as <-. now rewrite app_nil_r.
  - eapply outer_step with (i := AI_invoke addr); [|exact I| | |exact H].
    + rewrite focus_values. reflexivity.
    + eapply r_label with (lh := LH_base [] tail)
        (es := v_to_e_list args ++ [AI_invoke addr])
        (es' := [wrap 1 (Build_frame (args ++ defaults) inst) (to_e_list body)]);
        try reflexivity.
      * eapply invoke_native_step with (result_types := [T_num T_i64]); [exact F|exact L|exact D0].
      * cbn [lfill]. change (@seq.cat) with (@app). cbn [v_to_e_list List.map app].
        now rewrite <- app_assoc.
    + intros h t g es R.
      destruct (step_focus _ _ _ _ _ _ _ _ R) as (b & r & a & E & D).
      rewrite focus_values in E. cbn in E. rewrite app_nil_r in E. injection E as <- <- <-.
      destruct (D _ _ _ _ _ _ F) as (-> & -> & -> & below & actual & ds & B & Len & Def & ->).
      destruct (invoke_arguments args below actual B (eq_trans L (eq_sym Len))) as (-> & <-).
      rewrite D0 in Def. injection Def as <-. repeat split.
Qed.
End Nested.
