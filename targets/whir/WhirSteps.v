From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem.
From PQAI Require Import Steps Determinacy Termination.
From Specs Require Import ProtocolContract.
From PQAI Require Import ProtocolSteps.
Import ListNotations.
Local Open Scope list_scope.

(* Step inversion extending ProtocolSteps to BI_if and BI_block (void). *)
Section WhirInversion.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition whir_effect (hs : host_state) (s : store_record) (f : frame) redex
    (hs' : host_state) (s' : store_record) (f' : frame)
    (pop push : list administrative_instruction) : Prop :=
  (match redex with AI_label _ _ _ => True | _ => hs' = hs /\ f' = f end) /\
  match redex with
  | AI_basic (BI_if bt e1 e2) =>
      s' = s /\ exists x, pop = [i32_value x] /\
        ((x = I32.zero /\ push = [AI_basic (BI_block bt e2)]) \/
         (x <> I32.zero /\ push = [AI_basic (BI_block bt e1)]))
  | AI_basic (BI_block (BT_valtype None) es) =>
      s' = s /\ pop = [] /\ push = [AI_label 0 [] (to_e_list es)]
  | AI_basic (BI_br _) => False
  | AI_label n cont body =>
      (pop = [] /\ exists body', reduce hs s f body hs' s' f' body' /\
         push = [AI_label n cont body']) \/
      (hs' = hs /\ f' = f /\ s' = s /\ pop = [] /\ const_list body = true /\ push = body) \/
      body = [AI_trap] \/
      (hs' = hs /\ f' = f /\ s' = s /\ pop = [] /\ exists k (hole : lholed k) vs,
        const_list vs = true /\ List.length vs = n /\
        body = lfill hole (vs ++ [AI_basic (BI_br (N.of_nat k))]) /\ push = vs ++ cont)
  | _ => True
  end.

Definition whir_tracked redex :=
  match redex with
  | AI_basic (BI_if _ _ _ | BI_block (BT_valtype None) _ | BI_br _) | AI_label _ _ _ => True
  | _ => False
  end.

Ltac expose :=
  repeat first [progress cbn [focus] | rewrite value_is_const];
  cbn [is_const e_to_v_opt focus app].

Lemma whir_invert_step hs s f es hs' s' f' es' :
  reduce hs s f es hs' s' f' es' ->
  forall b r a, focus es = Some (b,r,a) -> whir_tracked r ->
  exists pre pop push, b = pre ++ pop /\ es' = pre ++ push ++ a /\
    whir_effect hs s f r hs' s' f' pop push.
Proof.
  intro Hstep. induction Hstep; change (@seq.cat) with (@app) in *.
  1: destruct H; change (@seq.cat) with (@app) in *.
  all: try solve [expose; intros ? ? ? E; injection E as <- <- <-; contradiction].
  all: try solve [subst; rewrite focus_values; expose; intros ? ? ? E; injection E as <- <- <-; contradiction].
  all: try solve [rewrite focus_const by assumption; expose; intros ? ? ? E; injection E as <- <- <-; contradiction].
  all: try solve [
    destruct (focus_base lh [AI_trap]) as (vs & tail & _ & Hfill);
    rewrite Hfill in H0; subst es; rewrite focus_values;
    intros ? ? ? E; injection E as <- <- <-; contradiction].
  all: lazymatch goal with
  | |- context [BI_if] =>
    expose; intros b r a E _; injection E as <- <- <-;
    match goal with
    | |- exists _ _ _, ?pop = _ /\ ?push = _ /\ _ =>
      exists [], pop, push; split; [reflexivity |]; split; [rewrite app_nil_r; reflexivity |];
      split; [auto |]; split; [reflexivity |]; eexists; split; [reflexivity |];
      first [solve [left; auto] | solve [right; auto]]
    end
  | Htb : expand _ ?tb = Some (Tf ?t1s ?t2s) |- context [BI_block ?tb ?bes] =>
    rewrite focus_const by assumption; expose; intros b r a E T;
    injection E as <- <- <-; destruct tb as [| [vt|]]; try contradiction;
    cbn [expand] in Htb; injection Htb as <- <-;
    match goal with
    | Hvs : is_true (const_list ?vs) |- _ =>
      destruct vs; [| cbn in *; lia]
    end;
    cbn [length] in *; subst;
    exists [], [], [AI_label 0 [] (to_e_list bes)];
    split; [reflexivity |]; split; [rewrite app_nil_r; reflexivity |];
    repeat split
  | H1 : lfill ?lh _ = ?les, H2 : lfill ?lh _ = ?les' |- _ =>
    subst les les'; destruct lh as [vs tail | j vs n cont hole tail]; cbn [lfill];
      change (@seq.cat) with (@app) in *; rewrite focus_values;
    [ destruct (step_focus _ _ _ _ _ _ _ _ Hstep) as (p & r & t & Hfocus & _);
      rewrite (focus_tail _ tail _ _ _ Hfocus); intros b red a E T;
      injection E as <- <- <-;
      destruct (IHHstep _ _ _ Hfocus T) as (pre & pop & push & -> & -> & H);
      exists (v_to_e_list vs ++ pre), pop, push; now rewrite <- !app_assoc
    | intros b r a E _; injection E as <- <- <-;
      exists (v_to_e_list vs), [], [AI_label n cont (lfill hole es')];
      split; [now rewrite app_nil_r |]; split; [reflexivity |];
      split; [exact I |]; left; split; [reflexivity |];
      exists (lfill hole es'); split; [eapply r_label; [exact Hstep | reflexivity | reflexivity] | reflexivity] ]
  | |- context [AI_label] =>
    expose; intros b r a E _; injection E as <- <- <-;
    match goal with
    | |- exists _ _ _, ?pop = _ /\ ?push = _ /\ _ =>
      exists [], pop, push; split; [reflexivity |]; split; [rewrite app_nil_r; reflexivity |];
      split; [exact I |];
      first [ solve [right; left; repeat split; assumption]
            | solve [right; right; left; reflexivity]
            | solve [right; right; right; repeat split; do 3 eexists; repeat split; eauto] ]
    end
  end.
Qed.

Lemma if_code goal hs s caller inner (c : bool) e1 e2 tail :
  finishes goal (running hs s caller inner
    (AI_basic (BI_block (BT_valtype None) (if c then e1 else e2)) :: tail)) ->
  finishes goal (running hs s caller inner
    (i32_value (wasm_bool c) :: AI_basic (BI_if (BT_valtype None) e1 e2) :: tail)).
Proof.
  eapply (running_step _ (step _)) with (i := BI_if (BT_valtype None) e1 e2); [reflexivity|exact I| |].
  - eapply r_label with (lh := LH_base [] tail)
      (es := [i32_value (wasm_bool c); AI_basic (BI_if (BT_valtype None) e1 e2)])
      (es' := [AI_basic (BI_block (BT_valtype None) (if c then e1 else e2))]);
      try reflexivity.
    destruct c; apply r_simple; [apply rs_if_true; discriminate | apply rs_if_false; reflexivity].
  - intros hs' s' f' es' H.
    destruct (whir_invert_step _ _ _ _ _ _ _ _ H [i32_value (wasm_bool c)]
      (AI_basic (BI_if (BT_valtype None) e1 e2)) tail eq_refl I)
      as (pre & pop & push & E & -> & [-> ->] & -> & x & -> & T).
    change ([] ++ [i32_value (wasm_bool c)] = pre ++ [i32_value x]) in E.
    apply app_inj_tail in E as [<- V]. injection V as <-.
    destruct T as [[C ->]|[C ->]]; destruct c; try contradiction; try discriminate; repeat split.
Qed.

Lemma block_code goal hs s caller inner es tail :
  finishes goal (running hs s caller inner (AI_label 0 [] (to_e_list es) :: tail)) ->
  finishes goal (running hs s caller inner (AI_basic (BI_block (BT_valtype None) es) :: tail)).
Proof.
  eapply (running_step _ (step _)) with (i := BI_block (BT_valtype None) es); [reflexivity|exact I| |].
  - eapply r_label with (lh := LH_base [] tail)
      (es := [AI_basic (BI_block (BT_valtype None) es)])
      (es' := [AI_label 0 [] (to_e_list es)]); try reflexivity.
    eapply r_block with (vs := []) (t1s := []) (t2s := []); reflexivity.
  - intros hs' s' f' es' H.
    destruct (whir_invert_step _ _ _ _ _ _ _ _ H []
      (AI_basic (BI_block (BT_valtype None) es)) tail eq_refl I)
      as (pre & pop & push & E & -> & [-> ->] & -> & -> & ->).
    rewrite app_nil_r in E. subst pre. repeat split.
Qed.

Lemma label_empty_code goal hs s caller inner tail :
  finishes goal (running hs s caller inner tail) ->
  finishes goal (running hs s caller inner (AI_label 0 [] [] :: tail)).
Proof.
  intro Hnext. eapply (forced _ (step _)) with (next := running hs s caller inner tail).
  - apply wrapper_step.
    eapply r_label with (lh := LH_base [] tail) (es := [AI_label 0 [] []]) (es' := []);
      try reflexivity.
    apply r_simple, rs_label_const. reflexivity.
  - intros [[[hs' s'] f'] es'] Hframe.
    destruct (step_focus _ _ _ _ _ _ _ _ Hframe) as (b & r & a & Hf & Hallowed).
    cbn in Hf. injection Hf as <- <- <-. cbn [allowed app] in Hallowed.
    destruct Hallowed as [(-> & inner' & body' & Hlabel & ->) |
      (_ & _ & _ & [[Hc _] | [Hc | (k & hole & vs & jump & Hvs & Hjump & Hc)]])].
    + destruct (whir_invert_step _ _ _ _ _ _ _ _ Hlabel []
        (AI_label 1 [] (AI_label 0 [] [] :: tail)) [] eq_refl I)
        as (pre & pop & push & E & -> & _ &
          [(-> & body & Hbody & ->) | [(-> & -> & -> & _ & Hc & _) | [Hc |
            (-> & -> & -> & _ & k & hole & vs & Hvs & Hlen & Hb & _)]]]).
      * rewrite app_nil_r in E. subst pre.
        destruct (whir_invert_step _ _ _ _ _ _ _ _ Hbody [] (AI_label 0 [] []) tail eq_refl I)
          as (pre' & pop' & push' & E' & -> & _ &
            [(-> & b' & Hb' & ->) | [(-> & -> & -> & -> & _ & ->) | [Hc |
              (_ & _ & _ & _ & k & hole & vs & Hvs & _ & Hb & _)]]]).
        -- exfalso. exact (values_stop hs s inner [] (_, _, _, _) Hb').
        -- rewrite app_nil_r in E'. subst pre'. reflexivity.
        -- discriminate.
        -- exfalso. destruct (focus_jump _ hole vs (AI_basic (BI_br (N.of_nat k))) Hvs eq_refl)
             as (? & ? & ? & F & _). rewrite <- Hb in F. discriminate.
      * discriminate.
      * discriminate.
      * exfalso.
        destruct (focus_jump _ hole vs (AI_basic (BI_br (N.of_nat k))) Hvs eq_refl)
          as (p & red & t & F & Hr).
        rewrite <- Hb in F. cbn in F. injection F as <- <- <-.
        destruct Hr as [Hj | (n & es & j & hole' & Hr)]; [discriminate |].
        injection Hr as _ _ Hempty.
        destruct (focus_jump _ hole' vs (AI_basic (BI_br (N.of_nat k))) Hvs eq_refl)
          as (? & ? & ? & F' & _). rewrite <- Hempty in F'. discriminate.
    + discriminate.
    + discriminate.
    + exfalso.
      assert (Hnot : is_const jump = false) by (destruct Hjump as [-> | [a ->]]; reflexivity).
      destruct (focus_jump _ hole vs jump Hvs Hnot) as (b & r & a & Hf & Hr).
      rewrite <- Hc in Hf. cbn in Hf. injection Hf as <- <- <-.
      destruct Hr as [<- | (n & es & j & hole' & Hr)].
      * destruct Hjump as [Hj | [a Hj]]; discriminate.
      * injection Hr as _ _ Hbody.
        destruct (focus_jump _ hole' vs jump Hvs Hnot) as (p & red & t & F & Hr').
        rewrite <- Hbody in F. cbn in F. injection F as <- <- <-.
        destruct Hr' as [<- | (n' & es0 & j' & hole'' & Hr')].
        -- destruct Hjump as [Hj | [a Hj]]; discriminate.
        -- injection Hr' as _ _ Hempty.
           destruct (focus_jump _ hole'' vs jump Hvs Hnot) as (? & ? & ? & F' & _).
           rewrite <- Hempty in F'. discriminate.
  - exact Hnext.
Qed.

(* Lift a deterministic step inside AI_label 0 [] (code) :: tail. *)
Lemma inner_changing_step goal t hs s caller inner code next before i after tail :
  focus code = Some (before, AI_basic i, after) -> straight i ->
  reduce hs s inner code hs t inner next ->
  (forall hs' s' f' es', reduce hs s inner code hs' s' f' es' ->
     hs' = hs /\ s' = t /\ f' = inner /\ es' = next) ->
  finishes goal (running hs t caller inner (AI_label 0 [] next :: tail)) ->
  finishes goal (running hs s caller inner (AI_label 0 [] code :: tail)).
Proof.
  intros Hfocus Hi Hstep Hunique Hnext.
  eapply (forced _ (step _)) with (next := running hs t caller inner (AI_label 0 [] next :: tail)).
  - apply wrapper_step.
    eapply r_label with (lh := LH_rec [] 0 [] (LH_base [] []) tail) (es := code) (es' := next);
      [exact Hstep | |]; cbn [lfill]; rewrite app_nil_r; reflexivity.
  - intros [[[hs' s'] f'] es'] Hframe.
    destruct (step_focus _ _ _ _ _ _ _ _ Hframe) as (b & r & a & Hf & Hallowed).
    cbn in Hf. injection Hf as <- <- <-. cbn [allowed app] in Hallowed.
    destruct Hallowed as [(-> & inner' & body' & Hlabel & ->) |
      (_ & _ & _ & [[Hc _] | [Hc | (k & hole & vs & jump & Hvs & Hjump & Hc)]])].
    + destruct (whir_invert_step _ _ _ _ _ _ _ _ Hlabel []
        (AI_label 1 [] (AI_label 0 [] code :: tail)) [] eq_refl I)
        as (pre & pop & push & E & -> & _ &
          [(-> & body & Hbody & ->) | [(-> & -> & -> & _ & Hc & _) | [Hc |
            (-> & -> & -> & _ & k & hole & vs & Hvs & Hlen & Hb & _)]]]).
      * rewrite app_nil_r in E. subst pre.
        destruct (whir_invert_step _ _ _ _ _ _ _ _ Hbody [] (AI_label 0 [] code) tail eq_refl I)
          as (pre' & pop' & push' & E' & -> & _ &
            [(-> & b' & Hb' & ->) | [(-> & -> & -> & -> & Hc & _) | [Hc |
              (_ & _ & _ & _ & k & hole & vs & Hvs & _ & Hb & _)]]]).
        -- rewrite app_nil_r in E'. subst pre'.
           destruct (Hunique _ _ _ _ Hb') as (-> & -> & -> & ->). reflexivity.
        -- exfalso. clear - Hfocus Hc. revert before Hfocus.
           induction code as [| e code IH]; [discriminate |].
           cbn in Hc. apply andb_prop in Hc as [He Hc]. cbn. rewrite He.
           destruct (focus code) as [[[b r] a] |]; [| discriminate].
           intros before H; injection H as <- -> ->. exact (IH Hc _ eq_refl).
        -- subst code. discriminate.
        -- exfalso. eapply no_jump; [exact Hfocus | exact Hi | exact Hvs | | exact Hb]. eauto.
      * discriminate.
      * discriminate.
      * exfalso.
        destruct (focus_jump _ hole vs (AI_basic (BI_br (N.of_nat k))) Hvs eq_refl)
          as (p & red & t' & F & Hr).
        rewrite <- Hb in F. cbn in F. injection F as <- <- <-.
        destruct Hr as [Hj | (n & es & j & hole' & Hr)]; [discriminate |].
        injection Hr as _ _ Hcode.
        eapply no_jump; [exact Hfocus | exact Hi | exact Hvs | | exact Hcode]. eauto.
    + discriminate.
    + discriminate.
    + exfalso.
      assert (Hnot : is_const jump = false) by (destruct Hjump as [-> | [a ->]]; reflexivity).
      destruct (focus_jump _ hole vs jump Hvs Hnot) as (b & r & a & Hf & Hr).
      rewrite <- Hc in Hf. cbn in Hf. injection Hf as <- <- <-.
      destruct Hr as [<- | (n & es & j & hole' & Hr)].
      * destruct Hjump as [Hj | [a Hj]]; discriminate.
      * injection Hr as _ _ Hbody.
        destruct (focus_jump _ hole' vs jump Hvs Hnot) as (p & red & t' & F & Hr').
        rewrite <- Hbody in F. cbn in F. injection F as <- <- <-.
        destruct Hr' as [<- | (n' & es0 & j' & hole'' & Hr')].
        -- destruct Hjump as [Hj | [a Hj]]; discriminate.
        -- injection Hr' as _ _ Hcode.
           eapply no_jump; [exact Hfocus | exact Hi | exact Hvs | right; exact Hjump | exact Hcode].
  - exact Hnext.
Qed.

(* Branching with br 1 from inside AI_label 0 [] returns w from the function. *)
Lemma inner_br1_result (goal : state -> Prop) hs s caller inner w tail :
  goal (hs, s, caller, [i32_value w]) ->
  finishes goal (running hs s caller inner
    (AI_label 0 [] [i32_value w; AI_basic (BI_br 1%N)] :: tail)).
Proof.
  intro Hdone.
  eapply (forced _ (step _)) with (next := (hs, s, caller, [AI_frame 1 inner [i32_value w]])).
  - apply r_frame, r_simple.
    eapply rs_br with (i := 1) (lh := LH_rec [] 0 [] (LH_base [] []) tail) (vs := [i32_value w]);
      reflexivity.
  - intros [[[hs' s'] f'] es'] Hframe.
    destruct (step_focus _ _ _ _ _ _ _ _ Hframe) as (b & r & a & Hf & Hallowed).
    cbn [focus is_const e_to_v_opt] in Hf. injection Hf as <- <- <-.
    cbn [allowed app] in Hallowed.
    destruct Hallowed as [(-> & inner' & body' & Hlabel & ->) |
      (_ & _ & _ & [[Hc _] | [Hc | (k & hole & vs & jump & Hvs & Hjump & Hc)]])].
    + destruct (whir_invert_step _ _ _ _ _ _ _ _ Hlabel []
        (AI_label 1 [] (AI_label 0 [] [i32_value w; AI_basic (BI_br 1%N)] :: tail)) [] eq_refl I)
        as (pre & pop & push & E & -> & _ &
          [(-> & body & Hbody & ->) | [(-> & -> & -> & _ & Hc & _) | [Hc |
            (-> & -> & -> & -> & k & hole & vs & Hvs & Hlen & Hb & ->)]]]).
      * rewrite app_nil_r in E. subst pre.
        destruct (whir_invert_step _ _ _ _ _ _ _ _ Hbody []
          (AI_label 0 [] [i32_value w; AI_basic (BI_br 1%N)]) tail eq_refl I)
          as (pre' & pop' & push' & E' & -> & _ &
            [(-> & b' & Hb' & ->) | [(_ & _ & _ & _ & Hc & _) | [Hc |
              (_ & _ & _ & _ & k & hole & vs & Hvs & _ & Hb & _)]]]).
        -- destruct (whir_invert_step _ _ _ _ _ _ _ _ Hb' [i32_value w]
             (AI_basic (BI_br 1%N)) [] eq_refl I)
             as (? & ? & ? & _ & _ & _ & F). contradiction.
        -- discriminate.
        -- discriminate.
        -- destruct (focus_jump _ hole vs (AI_basic (BI_br (N.of_nat k))) Hvs eq_refl)
             as (p & red & t & F & Hr).
           rewrite <- Hb in F. cbn in F. injection F as <- <- <-.
           destruct Hr as [Hj | (? & ? & ? & ? & Hj)]; [| discriminate].
           injection Hj as Hk.
           destruct hole as [ws rest | j ws n cont hole' tail']; [cbn in Hk; discriminate |].
           cbn in Hb. destruct ws as [| z [| z2 ws]]; cbn in Hb; try discriminate.
           injection Hb as _ Hbr _. apply (f_equal is_const) in Hbr.
           rewrite value_is_const in Hbr. discriminate.
      * discriminate.
      * discriminate.
      * rewrite app_nil_r in E. subst pre.
        destruct (focus_jump _ hole vs (AI_basic (BI_br (N.of_nat k))) Hvs eq_refl)
          as (p & red & t & F & Hr).
        rewrite <- Hb in F. cbn in F. injection F as <- <- <-.
        destruct Hr as [Hj | (n & es & j & hole' & Hr)]; [discriminate |].
        injection Hr as _ _ Hinner.
        destruct (focus_jump _ hole' vs (AI_basic (BI_br (N.of_nat k))) Hvs eq_refl)
          as (p' & red' & t' & F' & Hr').
        rewrite <- Hinner in F'. cbn in F'. injection F' as <- <- <-.
        destruct Hr' as [Hj | (? & ? & ? & ? & Hj)]; [| discriminate].
        destruct hole' as [ws0 rest0 | j0 ws0 n0 cont0 hole0 tail0].
        2: { cbn in Hinner. destruct ws0 as [| z [| z2 ws0]]; cbn in Hinner; try discriminate.
             injection Hinner as _ Hbr _. apply (f_equal is_const) in Hbr.
             rewrite value_is_const in Hbr. discriminate. }
        destruct vs as [| v [| v' vs]]; try discriminate.
        destruct ws0 as [| z ws0].
        -- cbn in Hinner. injection Hinner as <- _. reflexivity.
        -- destruct ws0 as [| z2 ws0]; cbn in Hinner; injection Hinner as _ H _.
           ++ subst v. discriminate.
           ++ apply (f_equal is_const) in H. rewrite value_is_const in H. discriminate.
    + discriminate.
    + discriminate.
    + exfalso.
      assert (Hnot : is_const jump = false) by (destruct Hjump as [-> | [a ->]]; reflexivity).
      destruct (focus_jump _ hole vs jump Hvs Hnot) as (b & r & a & Hf & Hr).
      rewrite <- Hc in Hf. cbn in Hf. injection Hf as <- <- <-.
      destruct Hr as [<- | (n & es & j & hole' & Hr)].
      * destruct Hjump as [Hj | [a Hj]]; discriminate.
      * injection Hr as _ _ Hbody.
        destruct (focus_jump _ hole' vs jump Hvs Hnot) as (p & red & t & F & Hr').
        rewrite <- Hbody in F. cbn in F. injection F as <- <- <-.
        destruct Hr' as [<- | (n' & es0 & j' & hole'' & Hr')].
        -- destruct Hjump as [Hj | [a Hj]]; discriminate.
        -- injection Hr' as _ _ Hinner.
           destruct (focus_jump _ hole'' vs jump Hvs Hnot) as (? & ? & ? & F'' & Hr'').
           rewrite <- Hinner in F''. cbn in F''. injection F'' as <- <- <-.
           destruct Hr'' as [<- | (? & ? & ? & ? & Hr'')]; [destruct Hjump as [? | [? ?]] |]; discriminate.
  - pose (v := word w).
    change (finishes goal (hs, s, caller, [AI_frame 1 inner [v_to_e v]])).
    eapply (forced _ (step _)) with (next := (hs, s, caller, [v_to_e v])).
    + apply r_simple, rs_local_const; reflexivity.
    + intros [[[hs' s'] f'] es'] Hframe.
      destruct (step_focus _ _ _ _ _ _ _ _ Hframe) as (b & r & a & Hf & Hallowed).
      cbn in Hf. injection Hf as <- <- <-. cbn [allowed app] in Hallowed.
      destruct Hallowed as [(_ & inner' & body' & Hbody & _) |
        (-> & -> & -> & [[_ ->] | [Hc | (k & hole & vs & jump & Hvs & Hjump & Hc)]])].
      * exfalso. exact (values_stop _ _ _ [v] (_, _, _, _) Hbody).
      * reflexivity.
      * discriminate.
      * exfalso. apply (value_no_jump v _ hole vs jump) in Hc; [exact Hc | exact Hvs |].
        destruct Hjump as [-> | [a ->]]; reflexivity.
    + apply done; [exact Hdone |]. intro t. exact (values_stop hs s caller [v] t).
Qed.
End WhirInversion.
