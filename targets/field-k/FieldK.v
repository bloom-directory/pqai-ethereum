From Stdlib Require Import List NArith ZArith Bool Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From PQAI Require Import ArtifactBytes Steps.
From Specs Require Import FieldKContract.
Import ListNotations.
Local Open Scope list_scope.

(* The contract quantifies over every successor, so a trace is not enough.
   Each configuration is inverted through its focus: the first instruction
   that is not a value. Evaluation contexts never move the focus. *)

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

(* A configuration with exactly one successor. *)
Lemma forced goal here next :
  reduce_tuple here next -> (forall t, reduce_tuple here t -> t = next) ->
  finishes goal next -> finishes goal here.
Proof.
  intros Hstep Hunique Hnext. apply step; [now exists next |].
  intros t Ht. now rewrite (Hunique t Ht).
Qed.

Definition running hs s (caller : frame) inner code : state :=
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
Lemma running_step goal hs s caller inner code next before i after :
  focus code = Some (before, AI_basic i, after) -> straight i ->
  reduce hs s inner code hs s inner next ->
  (forall hs' s' f' es', reduce hs s inner code hs' s' f' es' ->
     hs' = hs /\ s' = s /\ f' = inner /\ es' = next) ->
  finishes goal (running hs s caller inner next) ->
  finishes goal (running hs s caller inner code).
Proof.
  intros Hfocus Hi Hstep Hunique. apply forced.
  - apply r_frame. eapply r_label with (lh := LH_rec [] 1 [] (LH_base [] []) []).
    + exact Hstep.
    + cbn. now rewrite app_nil_r.
    + cbn. now rewrite app_nil_r.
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

Lemma local_get_code goal hs s caller inner vs j v tail :
  lookup_N (f_locs inner) j = Some v ->
  finishes goal (running hs s caller inner (v_to_e_list vs ++ v_to_e v :: tail)) ->
  finishes goal (running hs s caller inner (v_to_e_list vs ++ AI_basic (BI_local_get j) :: tail)).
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

Lemma binop_i64_code goal hs s caller inner vs x y op z tail :
  app_binop (Binop_i op) (VAL_int64 x) (VAL_int64 y) = Some (VAL_int64 z) ->
  finishes goal (running hs s caller inner (v_to_e_list vs ++ i64_value z :: tail)) ->
  finishes goal (running hs s caller inner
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
  finishes (hs, s, caller, [v_to_e v]) (running hs s caller inner [v_to_e v]).
Proof.
  eapply forced with (next := (hs, s, caller, [AI_frame 1 inner [v_to_e v]])).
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
    + apply done. intro t. exact (values_stop hs s caller [v] t).
Qed.

(* Invoking a native binary function with no extra locals has one successor. *)
Lemma binary_call goal hs s caller a inst index body x y :
  lookup_N (s_funcs s) a = Some (FC_func_native signature inst (Build_module_func index [] body)) ->
  finishes goal (running hs s caller (Build_frame [word x; word y] inst) (to_e_list body)) ->
  finishes goal (hs, s, caller, v_to_e_list [word x; word y] ++ [AI_invoke a]).
Proof.
  intros Ha. apply forced.
  - eapply (r_invoke_native (ts := []) (vs := [word x; word y]) (defaults := []));
      [exact Ha | reflexivity ..].
  - intros [[[hs' s'] f'] es'] Hstep.
    destruct (step_focus _ _ _ _ _ _ _ _ Hstep) as (b & r & tail & Hf & Hallowed).
    cbn in Hf. injection Hf as <- <- <-.
    destruct (Hallowed _ _ _ _ _ _ Ha) as
      (-> & -> & -> & below & args & defaults & Hbefore & Hlen & Hdefaults & ->).
    injection Hdefaults as <-.
    destruct args as [| v1 [| v2 [| v3 args]]]; try discriminate Hlen.
    change [$VN VAL_int64 x; $VN VAL_int64 y] with ([] ++ [v_to_e (word x); v_to_e (word y)]) in Hbefore.
    apply app_two in Hbefore as (<- & H1 & H2).
    assert (Hinj : forall v z, v_to_e (word z) = v_to_e v -> v = word z).
    { intros [n | n | r] z; [| | destruct r]; cbn; try discriminate.
      intro H; now injection H as <-. }
    now rewrite (Hinj _ _ H1), (Hinj _ _ H2).
Qed.

Definition add_function :=
  Build_module_func 0%N [] [BI_local_get 0%N; BI_local_get 1%N; BI_binop T_i64 (Binop_i BOI_xor)].

Lemma add_finishes hs s caller a inst x y :
  lookup_N (s_funcs s) a = Some (FC_func_native signature inst add_function) ->
  finishes (hs, s, caller, v_to_e_list [word (sum x y)])
           (hs, s, caller, v_to_e_list [word x; word y] ++ [AI_invoke a]).
Proof.
  intro Ha. eapply binary_call; [exact Ha |].
  apply (local_get_code _ hs s caller _ [] 0%N (word x)); [reflexivity |].
  apply (local_get_code _ hs s caller _ [word x] 1%N (word y)); [reflexivity |].
  apply (binop_i64_code _ hs s caller _ [] x y BOI_xor (sum x y) []); [reflexivity |].
  apply returned.
Qed.

(* A linked export reaches the function the module declares at that index. *)
Lemma linked_function label m s inst a index fn :
  linked label m s inst a ->
  (forall i, exported_as label m i -> i = index) ->
  lookup_N (mod_funcs m) index = Some fn ->
  lookup_N (mod_types m) (modfunc_type fn) = Some signature ->
  lookup_N (s_funcs s) a = Some (FC_func_native signature inst fn).
Proof.
  intros (_ & Hfuncs & i & Hexport & Ha) Hunique Hfn Htype.
  rewrite (Hunique i Hexport) in Ha. clear i Hexport Hunique.
  unfold lookup_N in Hfn, Ha. revert Hfn Ha. generalize (N.to_nat index) as n.
  induction Hfuncs as [| g b gs bs (ty & Hty & Hb) _ IH]; intros [| n]; cbn; try discriminate.
  - intros Hg Hb'. injection Hg as ->. injection Hb' as ->. congruence.
  - exact (IH n).
Qed.
End Determinacy.

Definition add_module := Build_module [signature] [add_function] [] [] [] [] [] None []
  [Build_module_export (list_byte_of_string "k_add") (MED_func 0%N)].

Lemma module_parses : run_parse_module k_bytes = Some add_module.
Proof. vm_compute. reflexivity. Qed.

Theorem add_accepted : FieldKContract.add k_bytes.
Proof.
  exists add_module. split; [exact module_parses |]. split.
  - repeat split. exists 0%N, add_function. repeat split. now left.
  - intros hfc memory runtime. split.
    + pose (inst := Build_moduleinst [signature] [0%N] [] [] [] [] [] []).
      exists (Build_store_record [FC_func_native signature inst add_function] [] [] [] [] []), inst, 0%N.
      split; [reflexivity |]. split.
      * constructor; [| constructor]. exists signature. now split.
      * exists 0%N. split; [now left | reflexivity].
    + intros s inst a Hlinked hs caller x y. apply (add_finishes hs s caller a inst).
      apply (linked_function _ _ _ _ _ 0%N _ Hlinked); [| reflexivity | reflexivity].
      intros i [H | []]. now injection H as <-.
Qed.
