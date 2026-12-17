From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From PQAI Require Import Steps Determinacy Termination.
From Specs Require Import KeccakContract.
Import ListNotations.
Local Open Scope list_scope.
From PQAI Require Import KeccakSteps KeccakGuards KeccakMemory.
From PQAI Require Import KeccakOps.
From PQAI Require Import KeccakRound.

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

Definition i64s n := repeat (T_num T_i64) n.
Definition round_signature := Tf (i64s 26) (i64s 25).
Definition round_function := Build_module_func 1%N (i64s 5) round_body.

Lemma begin_round goal hs s caller outer addr inst args tail :
  lookup_N (inst_funcs (f_inst outer)) 1%N = Some addr ->
  lookup_N (s_funcs s) addr = Some (FC_func_native round_signature inst round_function) ->
  List.length args = 26 ->
  finishes goal (running hs s caller outer
    (wrap 25 (Build_frame (args ++ repeat (val I64.zero) 5) inst) (to_e_list round_body) :: tail)) ->
  finishes goal (running hs s caller outer
    (v_to_e_list args ++ AI_basic (BI_call 1%N) :: tail)).
Proof.
  intros A F L H.
  eapply outer_step with (i := AI_basic (BI_call 1%N)) (updated := outer) (t := s)
    (next := v_to_e_list args ++ AI_invoke addr :: tail); [|exact I| | |].
  - rewrite focus_values. reflexivity.
  - eapply r_label with (lh := LH_base args tail) (es := [AI_basic (BI_call 1%N)])
      (es' := [AI_invoke addr]); try reflexivity. now apply r_call.
  - intros h t g es R.
    assert (E : focus (v_to_e_list args ++ AI_basic (BI_call 1%N) :: tail) =
      Some (v_to_e_list args ++ [],AI_basic (BI_call 1%N),tail))
      by (rewrite focus_values; reflexivity).
    destruct (invert_step _ _ _ _ _ _ _ _ R _ _ _ E I)
      as (pre & pop & push & B & -> & [-> ->] & -> & -> & a & J & ->).
    rewrite A in J. injection J as <-. rewrite !app_nil_r in B. now subst pre.
  - eapply outer_step with (i := AI_invoke addr); [|exact I| | |exact H].
    + rewrite focus_values. reflexivity.
    + eapply r_label with (lh := LH_base [] tail)
        (es := v_to_e_list args ++ [AI_invoke addr])
        (es' := [wrap 25 (Build_frame (args ++ repeat (val I64.zero) 5) inst) (to_e_list round_body)]);
        try reflexivity.
      * eapply invoke_native_step with (result_types := i64s 25); [exact F|exact L|reflexivity].
      * cbn [lfill]. change (@seq.cat) with (@app). cbn [v_to_e_list List.map app].
        now rewrite <- app_assoc.
    + intros h t g es R.
      destruct (step_focus _ _ _ _ _ _ _ _ R) as (b & r & a & E & D).
      rewrite focus_values in E. cbn in E. rewrite app_nil_r in E. injection E as <- <- <-.
      destruct (D _ _ _ _ _ _ F) as (-> & -> & -> & below & actual & ds & B & Len & Def & ->).
      destruct (invoke_arguments args below actual B (eq_trans L (eq_sym Len))) as (-> & <-).
      cbn in Def. injection Def as <-. repeat split.
Qed.

Fixpoint calls constants :=
  match constants with
  | [] => []
  | z :: rest => literal z :: BI_call 1%N :: calls rest
  end.

Lemma round_length a z : List.length (round a z) = 25.
Proof. unfold round. rewrite length_map. reflexivity. Qed.

Lemma calls_run goal hs s caller outer addr inst a constants tail :
  lookup_N (inst_funcs (f_inst outer)) 1%N = Some addr ->
  lookup_N (s_funcs s) addr = Some (FC_func_native round_signature inst round_function) ->
  List.length a = 25 ->
  finishes goal (running hs s caller outer
    (v_to_e_list (List.map val (fold_left round constants a)) ++ tail)) ->
  finishes goal (running hs s caller outer
    (v_to_e_list (List.map val a) ++ (to_e_list (calls constants) ++ tail))).
Proof.
  intros A F. revert a. induction constants as [|z cs IH]; intros a L H; [exact H|].
  change (finishes goal (running hs s caller outer (v_to_e_list (List.map val a) ++
    v_to_e (val (I64.repr z)) :: AI_basic (BI_call 1%N) :: (to_e_list (calls cs) ++ tail)))).
  rewrite <- stack_snoc.
  eapply begin_round; [exact A|exact F|rewrite length_app, length_map; change (List.length a + 1 = 26); lia|].
  rewrite <- app_assoc.
  pose proof (round_run hs s _ (nested_progress goal hs s caller outer 25
    (to_e_list (calls cs) ++ tail)) inst a z L) as R.
  rewrite map_app in R. apply R. intro f.
  apply resume; [rewrite length_map; apply round_length|].
  apply IH; [apply round_length|exact H].
Qed.
End Nested.
Section Run.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.
Definition read64 off := BI_load T_i64 None (Build_memarg off 3%N).
Definition write64 off := BI_store T_i64 None (Build_memarg off 3%N).
Definition wide bs := VAL_num (VAL_int64 (limb_value bs)).

Lemma load_code goal hs s caller inner vs p off m bs tail :
  smem s (f_inst inner) = Some m ->
  load m (offset p) off 8%N = Some bs ->
  finishes goal (running hs s caller inner (v_to_e_list vs ++ v_to_e (wide bs) :: tail)) ->
  finishes goal (running hs s caller inner
    (v_to_e_list vs ++ i32_value p :: AI_basic (read64 off) :: tail)).
Proof.
  intros M L. eapply (running_step _ (step _)) with (i := read64 off); [|exact I| |].
  - rewrite focus_values. reflexivity.
  - eapply r_label with (lh := LH_base vs tail)
      (es := [i32_value p; AI_basic (read64 off)]) (es' := [v_to_e (wide bs)]);
      try reflexivity.
    change (reduce hs s inner [i32_value p; AI_basic (read64 off)]
      hs s inner [num (VAL_int64 (limb_value bs))]).
    rewrite <- loaded. eapply r_load_success; [exact M|exact L].
  - intros hs' s' f' es' H.
    assert (F : focus (v_to_e_list vs ++ i32_value p :: AI_basic (read64 off) :: tail) =
      Some (v_to_e_list vs ++ [i32_value p], AI_basic (read64 off), tail))
      by (rewrite focus_values; reflexivity).
    destruct (invert_step _ _ _ _ _ _ _ _ H _ _ _ F I)
      as (pre & pop & push & E & -> & [-> ->] & -> & x & m' & -> & M' & ->).
    apply app_inj_tail in E as [<- V]. injection V as <-.
    rewrite M in M'. injection M' as <-.
    cbn [memarg_offset tnum_length]. rewrite L, loaded. repeat split.
Qed.

Lemma store_code goal hs s t caller inner vs q off x tail :
  smem_store s (f_inst inner) (offset q) off (VAL_int64 x) T_i64 = Some t ->
  finishes goal (running hs t caller inner (v_to_e_list vs ++ tail)) ->
  finishes goal (running hs s caller inner
    (v_to_e_list vs ++ i32_value q :: i64_value x :: AI_basic (write64 off) :: tail)).
Proof.
  intro W. eapply outer_step with (i := AI_basic (write64 off)); [|exact I| |].
  - rewrite focus_values. reflexivity.
  - eapply r_label with (lh := LH_base vs tail)
      (es := [i32_value q; i64_value x; AI_basic (write64 off)]) (es' := []);
      try reflexivity.
    apply r_store_success. exact W.
  - intros hs' s' f' es' H.
    assert (F : focus (v_to_e_list vs ++ i32_value q :: i64_value x :: AI_basic (write64 off) :: tail) =
      Some (v_to_e_list vs ++ [i32_value q; i64_value x], AI_basic (write64 off), tail))
      by (rewrite focus_values; reflexivity).
    destruct (invert_step _ _ _ _ _ _ _ _ H _ _ _ F I)
      as (pre & pop & push & E & -> & [-> ->] & a & v & -> & M).
    apply app_two in E as (<- & X & Y). injection X as <-. injection Y as <-.
    cbn [memarg_offset] in M. rewrite W in M. destruct M as [-> ->]. repeat split.
Qed.

Definition loads js := flat_map (fun i =>
  [BI_local_get 0%N; read64 (N.of_nat (8*i))]) js.
Definition chunk (bs : bytes) i := firstn 8 (skipn (8*i) bs).
Lemma load_chunk m p bs i :
  (p + 200 <= mem_length m)%N -> List.length bs = 200 -> slice m p bs -> i < 25 ->
  load m p (N.of_nat (8*i)) 8%N = Some (chunk bs i).
Proof.
  intros B L S J. unfold load.
  assert (B' : (p + (N.of_nat (8*i) + 8) <= mem_length m)%N) by lia. rewrite (proj2 (N.leb_le _ _) B').
  assert (Len : List.length (chunk bs i) = 8) by
    (unfold chunk; rewrite length_firstn, length_skipn, L; lia).
  apply slice_read; [exact Len|].
  intros j Hj. replace (p + N.of_nat (8*i) + N.of_nat j)%N with
    (p + N.of_nat (8*i+j))%N by lia.
  rewrite S by lia.
  rewrite <- (firstn_skipn (8*i) bs) at 1.
  rewrite nth_error_app2, length_firstn, L by (rewrite length_firstn, L; lia).
  replace (8*i+j - Nat.min (8*i) 200) with j by lia.
  rewrite <- (firstn_skipn 8 (skipn (8*i) bs)) at 1.
  rewrite nth_error_app1 by exact Hj. reflexivity.
Qed.

Lemma loads_run goal hs s caller inner p m bs js vs tail :
  lookup_N (f_locs inner) 0%N = Some (word p) ->
  smem s (f_inst inner) = Some m ->
  (offset p + 200 <= mem_length m)%N -> List.length bs = 200 -> slice m (offset p) bs ->
  (forall i, In i js -> i < 25) ->
  finishes goal (running hs s caller inner
    (v_to_e_list (vs ++ List.map val (List.map (fun i => limb_value (chunk bs i)) js)) ++ tail)) ->
  finishes goal (running hs s caller inner
    (v_to_e_list vs ++ (to_e_list (loads js) ++ tail))).
Proof.
  intros P M B L S. revert vs. induction js as [|i js IH]; intros vs J H.
  - rewrite app_nil_r in H. exact H.
  - apply (local_get_code _ (step _) hs s caller inner vs 0%N (word p)); [exact P|].
    apply (load_code _ hs s caller inner vs p (N.of_nat (8*i)) m (chunk bs i));
      [exact M|apply load_chunk; auto; apply J; now left|].
    rewrite <- stack_snoc. apply IH; [intros j E; apply J; now right|].
    rewrite <- app_assoc. exact H.
Qed.
Fixpoint stores j n :=
  match n with
  | O => []
  | S k => BI_local_get 2%N :: BI_local_get (N.of_nat (6+j)) ::
      write64 (N.of_nat (8*j)) :: stores (S j) k
  end.
Lemma stores_run goal hs caller inner ma q xs tail :
  lookup_N (f_locs inner) 2%N = Some (word q) ->
  inst_mems (f_inst inner) = [ma] ->
  forall s m pre j,
  lookup_N (s_mems s) ma = Some m ->
  f_locs inner = pre ++ List.map val xs -> List.length pre = 6+j ->
  (offset q + N.of_nat (8*(j+List.length xs)) <= mem_length m)%N ->
  (forall t m', untouched ma s t -> lookup_N (s_mems t) ma = Some m' ->
    meminst_type m' = meminst_type m -> mem_length m' = mem_length m ->
    slice m' (offset q + N.of_nat (8*j))%N (encode xs) ->
    (forall i, (i < offset q + N.of_nat (8*j) \/
       offset q + N.of_nat (8*(j+List.length xs)) <= i)%N ->
      mem_lookup i (meminst_data m') = mem_lookup i (meminst_data m)) ->
    finishes goal (running hs t caller inner tail)) ->
  finishes goal (running hs s caller inner (to_e_list (stores j (List.length xs)) ++ tail)).
Proof.
  intros Q Mi. induction xs as [|x xs IH]; intros s m pre j Ms Loc Len B H.
  - apply (H s m); try reflexivity; try assumption.
    + unfold untouched. repeat split. auto.
    + intros i E. inversion E.
  - cbn [List.length] in B.
    destruct (store_word s (f_inst inner) ma m (offset q) (N.of_nat (8*j)) x Mi Ms ltac:(lia))
      as (u & mu & W & U & Mu & T & L & X & O).
    apply (local_get_code _ (step _) hs s caller inner [] 2%N (word q)); [exact Q|].
    apply (local_get_code _ (step _) hs s caller inner [word q] (N.of_nat (6+j)) (val x)).
    + unfold lookup_N. rewrite Loc, Nat2N.id, nth_error_app2, Len, Nat.sub_diag by lia. reflexivity.
    + apply (store_code _ hs s u caller inner [] q (N.of_nat (8*j)) x); [exact W|].
      apply (IH u mu (pre ++ [val x]) (S j)); [exact Mu|now rewrite <- app_assoc| |lia|].
      * rewrite length_app, Len. cbn. lia.
      * intros t mt Ut Mt Tt Lt Y R. apply (H t mt);
          [eapply untouched_trans; eassumption|exact Mt|congruence|congruence| |].
        -- change (slice mt (offset q + N.of_nat (8*j))%N (limb_bytes x ++ encode xs)). apply slice_app.
           ++ intros i E. change (i < 8) in E. rewrite R by lia. exact (X i E).
           ++ change (List.length (limb_bytes x)) with 8.
              replace (offset q + N.of_nat (8*j) + N.of_nat 8)%N with
                (offset q + N.of_nat (8*S j))%N by lia. exact Y.
        -- intros i E. cbn [List.length] in E. rewrite R by lia. apply O. lia.
Qed.
End Run.
