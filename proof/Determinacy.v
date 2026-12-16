From Stdlib Require Import List NArith Bool.
From Wasm Require Import datatypes operations opsem.
Import ListNotations.
Local Open Scope list_scope.

(* Invert reductions at the first non-value instruction. The allowed
   relation constrains the instructions listed below and leaves the rest
   unrestricted. This does not assume global determinism of Wasm hosts. *)
Fixpoint focus (es : list administrative_instruction) :=
  match es with
  | [] => None
  | e :: es' =>
      if is_const e then
        match focus es' with
        | Some (before, redex, after) => Some (e :: before, redex, after)
        | None => None
        end
      else Some ([], e, es')
  end.

Lemma value_is_const v : is_const (v_to_e v) = true.
Proof. destruct v as [n | n | r]; [| | destruct r]; reflexivity. Qed.

Lemma focus_values vs es :
  focus (v_to_e_list vs ++ es) =
  match focus es with
  | Some (before, redex, after) => Some (v_to_e_list vs ++ before, redex, after)
  | None => None
  end.
Proof.
  induction vs as [| v vs IH]; simpl.
  - now destruct (focus es) as [[[before redex] after] |].
  - rewrite value_is_const, IH. now destruct (focus es) as [[[before redex] after] |].
Qed.

Lemma focus_const vs es : const_list vs = true ->
  focus (vs ++ es) =
  match focus es with
  | Some (before, redex, after) => Some (vs ++ before, redex, after)
  | None => None
  end.
Proof.
  induction vs as [| v vs IH]; simpl; intro Hvs.
  - now destruct (focus es) as [[[before redex] after] |].
  - apply andb_prop in Hvs as [Hv Hvs]. rewrite Hv, (IH Hvs).
    now destruct (focus es) as [[[before redex] after] |].
Qed.

Lemma focus_tail es tail before redex after :
  focus es = Some (before, redex, after) ->
  focus (es ++ tail) = Some (before, redex, after ++ tail).
Proof.
  revert before redex after. induction es as [| e es IH]; simpl; [discriminate |].
  intros before redex after. destruct (is_const e).
  - destruct (focus es) as [[[b r] a] |]; [| discriminate].
    intro H; injection H as <- <- <-. now rewrite (IH _ _ _ eq_refl).
  - intro H; now injection H as <- <- <-.
Qed.

Lemma focus_none es : focus es = None -> const_list es = true.
Proof.
  induction es as [| e es IH]; simpl; [reflexivity |].
  destruct (is_const e); [| discriminate].
  destruct (focus es) as [[[b r] a] |]; [discriminate | auto].
Qed.

Lemma focus_base (hole : lholed 0) es :
  exists vs tail, hole = LH_base vs tail /\ lfill hole es = v_to_e_list vs ++ es ++ tail.
Proof.
  refine (match hole as h in lholed n return
    match n as n0 return lholed n0 -> Prop with
    | O => fun h => exists vs tail, h = LH_base vs tail /\ lfill h es = v_to_e_list vs ++ es ++ tail
    | S _ => fun _ => True
    end h with
    | LH_base vs tail => _ | LH_rec _ _ _ _ _ _ => I end).
  exists vs, tail. now split.
Qed.

(* A branch or return under labels is focused on itself or on a label. *)
Lemma focus_jump k (hole : lholed k) vs jump :
  const_list vs = true -> is_const jump = false ->
  exists before redex after,
    focus (lfill hole (vs ++ [jump])) = Some (before, redex, after) /\
    (redex = jump \/ exists n es j (inner : lholed j),
       redex = AI_label n es (lfill inner (vs ++ [jump]))).
Proof.
  intros Hvs Hjump. destruct hole as [ws tail | j ws n es inner tail]; cbn [lfill].
  - do 3 eexists. split; [| left; reflexivity].
    rewrite focus_values, (focus_tail _ tail vs jump []); [reflexivity |].
    rewrite focus_const by exact Hvs. simpl. now rewrite Hjump, app_nil_r.
  - do 3 eexists. split; [| right; exists n, es, j, inner; reflexivity].
    rewrite focus_values. reflexivity.
Qed.

Section Determinacy.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* What one step may do when it starts at each instruction used here. *)
Definition allowed (hs : host_state) (s : store_record) (f : frame) before redex after
    (hs' : host_state) (s' : store_record) (f' : frame) es' : Prop :=
  match redex with
  | AI_basic (BI_local_get j) =>
      hs' = hs /\ s' = s /\ f' = f /\ exists v,
      lookup_N (f_locs f) j = Some v /\ es' = before ++ v_to_e v :: after
  | AI_basic (BI_binop t op) =>
      hs' = hs /\ s' = s /\ f' = f /\ exists below v1 v2,
      before = below ++ [AI_basic (BI_const_num v1); AI_basic (BI_const_num v2)] /\
      es' = below ++ match app_binop op v1 v2 with
                     | Some v => AI_basic (BI_const_num v)
                     | None => AI_trap
                     end :: after
  | AI_invoke a => forall params results inst index locals body,
      lookup_N (s_funcs s) a =
        Some (FC_func_native (Tf params results) inst (Build_module_func index locals body)) ->
      hs' = hs /\ s' = s /\ f' = f /\ exists below args defaults,
      before = below ++ v_to_e_list args /\
      List.length args = List.length params /\
      default_vals locals = Some defaults /\
      es' = below ++ AI_frame (List.length results) (Build_frame (args ++ defaults) inst)
        [AI_label (List.length results) [] (to_e_list body)] :: after
  | AI_label n cont body =>
      (exists body', reduce hs s f body hs' s' f' body' /\
         es' = before ++ AI_label n cont body' :: after) \/
      (hs' = hs /\ s' = s /\ f' = f /\
        ((const_list body = true /\ es' = before ++ body ++ after) \/
         body = [AI_trap] \/
         exists i (hole : lholed i) vs, const_list vs = true /\
           body = lfill hole (vs ++ [AI_basic (BI_br (N.of_nat i))])))
  | AI_frame n inner body =>
      (f' = f /\ exists inner' body', reduce hs s inner body hs' s' inner' body' /\
         es' = before ++ AI_frame n inner' body' :: after) \/
      (hs' = hs /\ s' = s /\ f' = f /\
        ((const_list body = true /\ es' = before ++ body ++ after) \/
         body = [AI_trap] \/
         exists i (hole : lholed i) vs jump, const_list vs = true /\
           (jump = AI_basic BI_return \/ exists a, jump = AI_return_invoke a) /\
           body = lfill hole (vs ++ [jump])))
  | _ => True
  end.

Ltac reassociate := repeat first
  [ rewrite <- app_assoc | rewrite <- app_comm_cons | progress cbn [app] ]; reflexivity.

Lemma allowed_in_context vs tail hs s f before redex after hs' s' f' es' :
  allowed hs s f before redex after hs' s' f' es' ->
  allowed hs s f (vs ++ before) redex (after ++ tail) hs' s' f' (vs ++ es' ++ tail).
Proof.
  destruct redex as [b | | | | a | | n cont body | n inner body]; try exact (fun _ => I).
  - destruct b; try exact (fun _ => I); cbn [allowed].
    + intros (-> & -> & -> & below & v1 & v2 & -> & ->). repeat split.
      exists (vs ++ below), v1, v2. split; reassociate.
    + intros (-> & -> & -> & v & Hv & ->). repeat split. exists v. split; [exact Hv |]. reassociate.
  - cbn [allowed]. intros H params results inst index locals body Ha.
    destruct (H _ _ _ _ _ _ Ha) as (-> & -> & -> & below & args & defaults & -> & Hlen & Hdef & ->).
    repeat split. exists (vs ++ below), args, defaults. repeat split; auto; reassociate.
  - cbn [allowed]. intros [(body' & Hbody & ->) | (-> & -> & -> & [[Hc ->] | H])].
    + left. exists body'. split; [exact Hbody | reassociate].
    + right. repeat split. left. split; [exact Hc | reassociate].
    + right. repeat split. now right.
  - cbn [allowed]. intros [(-> & inner' & body' & Hbody & ->) | (-> & -> & -> & [[Hc ->] | H])].
    + left. split; [reflexivity |]. exists inner', body'. split; [exact Hbody | reassociate].
    + right. repeat split. left. split; [exact Hc | reassociate].
    + right. repeat split. now right.
Qed.

Ltac find_focus :=
  repeat first [progress cbn [focus] | rewrite value_is_const];
  cbn [is_const e_to_v_opt focus app].

Lemma simple_focus hs s f es es' : reduce_simple es es' ->
  exists before redex after, focus es = Some (before, redex, after) /\
    allowed hs s f before redex after hs s f es'.
Proof.
  intro Hstep. destruct Hstep;
    change (@seq.cat) with (@app) in *; find_focus.
  all: try solve [do 3 eexists; split; [reflexivity | exact I]].
  - do 3 eexists. split; [reflexivity |]. repeat split.
    exists [], v1, v2. split; [reflexivity |]. now rewrite H0.
  - do 3 eexists. split; [reflexivity |]. repeat split.
    exists [], v1, v2. split; [reflexivity |]. now rewrite H0.
  - do 3 eexists. split; [reflexivity |]. right. repeat split. left.
    split; [exact H | now rewrite app_nil_r].
  - do 3 eexists. split; [reflexivity |]. right. repeat split. right. now left.
  - do 3 eexists. split; [reflexivity |]. right. repeat split. right. right.
    exists i, lh, vs. split; [exact H | now symmetry].
  - do 3 eexists. split; [reflexivity |]. right. repeat split. left.
    split; [exact H | now rewrite app_nil_r].
  - do 3 eexists. split; [reflexivity |]. right. repeat split. right. now left.
  - do 3 eexists. split; [reflexivity |]. right. repeat split. right. right.
    exists i, lh, vs, (AI_basic BI_return). repeat split; [exact H | now left | now symmetry].
  - destruct (focus_base lh [AI_trap]) as (vs & tail & _ & Hfill). rewrite Hfill in H0. subst es.
    rewrite focus_values. do 3 eexists. split; [reflexivity | exact I].
Qed.

Lemma step_focus hs s f es hs' s' f' es' :
  reduce hs s f es hs' s' f' es' ->
  exists before redex after, focus es = Some (before, redex, after) /\
    allowed hs s f before redex after hs' s' f' es'.
Proof.
  intro Hstep. induction Hstep; change (@seq.cat) with (@app) in *.
  1: now apply simple_focus.
  all: try solve [find_focus;
                  do 3 eexists; split; [reflexivity | exact I]].
  all: try solve [rewrite focus_const by assumption; find_focus;
                  do 3 eexists; split; [reflexivity | exact I]].
  - subst. rewrite focus_values. cbn [focus is_const e_to_v_opt].
    do 3 eexists. split; [reflexivity |]. cbn [allowed].
    intros params results inst' index locals body Ha.
    rewrite H in Ha. injection Ha as <- <- <- <- <- <-. repeat split.
    exists [], vs, defaults. repeat split; auto. now rewrite app_nil_r.
  - subst. rewrite focus_values. do 3 eexists. split; [reflexivity |].
    cbn [allowed]. intros params results inst index locals body Ha. congruence.
  - subst. rewrite focus_values. do 3 eexists. split; [reflexivity |].
    cbn [allowed]. intros params results inst index locals body Ha. congruence.
  - find_focus. do 3 eexists. split; [reflexivity |]. right. repeat split. right. right.
    exists i, lh, vs, (AI_return_invoke a). repeat split; [assumption | eauto | now symmetry].
  - find_focus. do 3 eexists. split; [reflexivity |]. repeat split. exists v. now split.
  - subst les les'. destruct IHHstep as (before & redex & after & Hfocus & Hallowed).
    destruct lh as [vs tail | j vs n cont inner tail]; cbn [lfill];
      change (@seq.cat) with (@app) in *; rewrite focus_values.
    + rewrite (focus_tail _ tail _ _ _ Hfocus). do 3 eexists. split; [reflexivity |].
      now apply allowed_in_context.
    + do 3 eexists. split; [reflexivity |]. left.
      exists (lfill inner es'). split; [| now rewrite app_nil_r].
      eapply r_label; [exact Hstep | reflexivity | reflexivity].
  - find_focus. do 3 eexists. split; [reflexivity |]. left. split; [reflexivity |].
    exists f', es'. now split.
Qed.

Lemma values_stop hs s f vs t : ~ reduce_tuple (hs, s, f, v_to_e_list vs) t.
Proof.
  destruct t as [[[hs' s'] f'] es']. intro Hstep.
  destruct (step_focus _ _ _ _ _ _ _ _ Hstep) as (b & r & a & Hfocus & _).
  rewrite <- (app_nil_r (v_to_e_list vs)), focus_values in Hfocus. discriminate.
Qed.

End Determinacy.
