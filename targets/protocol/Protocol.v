From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From PQAI Require Import Steps Determinacy Termination ArtifactBytes.
From Specs Require Import ProtocolContract.
Import ListNotations.
Local Open Scope list_scope.

From PQAI Require Import ProtocolSteps ProtocolGuards ProtocolMemory.

Definition read64 off := BI_load T_i64 None (Build_memarg off 3%N).
Definition wide bs := VAL_num (VAL_int64 (limb_value bs)).

(* The report is 32 bytes, each a constant or the range flag of one word. *)
Inductive item := Const (c : Z) | Flag (lo hi : Z) (w : nat).

Definition items : list item :=
  List.map Const [108;101;97;110;118;109;45;118;49;4;6]%Z ++
  [Flag 1 30 0; Flag 16 30 1; Flag 1 4 2; Flag 0 30 3; Flag 0 512 4]%Z ++
  List.map Const [0;1;2;3;4;5;0;0]%Z ++
  List.map (Flag 0 30) [5;6;7;8;9;10] ++
  List.map Const [0;0]%Z.

Definition c64 z := BI_const_num (VAL_int64 (I64.repr z)).
Definition le64 := BI_relop T_i64 (Relop_i (ROI_le SX_U)).
Definition ge64 := BI_relop T_i64 (Relop_i (ROI_ge SX_U)).
Definition and32 := BI_binop T_i32 (Binop_i BOI_and).

Definition item_code it :=
  match it with
  | Const c => [BI_const_num (VAL_int32 (I32.repr c))]
  | Flag lo hi w =>
      [BI_local_get 0%N; read64 (N.of_nat (8*w)); c64 hi; le64] ++
      if Z.eqb lo 0 then []
      else [BI_local_get 0%N; read64 (N.of_nat (8*w)); c64 lo; ge64; and32]
  end.

Definition pushes its := flat_map (fun it => BI_local_get 2%N :: item_code it) its.
Definition store8 i := BI_store T_i32 (Some Tp_i8) (Build_memarg (N.of_nat i) 0%N).
Definition stores k := List.map store8 (rev (seq 0 k)).

Definition guard error test :=
  BI_const_num (VAL_int32 (I32.repr error)) ::
    (compile test ++ [BI_br_if 0%N; BI_drop]).

Definition body :=
  guard (-2) (zero valid) ++ guard (-1) short ++ pushes items ++ stores 32 ++
  [BI_const_num (VAL_int32 (I32.repr 32))].
Definition parameters_function := Build_module_func 0%N [] body.

Definition protocol_module :=
  Build_module [signature] [parameters_function] [] [] [] [] [] None [memory_import]
    [Build_module_export (list_byte_of_string "protocol_parameters") (MED_func 0%N)].

Lemma module_parses : run_parse_module protocol_bytes = Some protocol_module.
Proof. vm_compute. reflexivity. Qed.

Lemma body_fixed : fixed_access body [] = true.
Proof. vm_compute. reflexivity. Qed.

(* Range bits for word w of the input, exactly as the comparisons compute them. *)
Definition word64 bs w := limb_value (firstn 8 (skipn (8*w) bs)).
Definition le_bit x hi :=
  wasm_bool (app_relop (Relop_i (ROI_le SX_U)) (VAL_int64 x) (VAL_int64 (I64.repr hi))).
Definition ge_bit x lo :=
  wasm_bool (app_relop (Relop_i (ROI_ge SX_U)) (VAL_int64 x) (VAL_int64 (I64.repr lo))).
Definition item_val bs it :=
  match it with
  | Const c => I32.repr c
  | Flag lo hi w =>
      if Z.eqb lo 0 then le_bit (word64 bs w) hi
      else I32.and (le_bit (word64 bs w) hi) (ge_bit (word64 bs w) lo)
  end.
Definition item_ok it := match it with Const _ => True | Flag _ _ w => w < 11 end.

Lemma items_ok : Forall item_ok items.
Proof.
  apply Forall_forall. intros it Hin. unfold items in Hin.
  repeat (destruct Hin as [<-|Hin]; [cbn [item_ok]; first [exact I | lia]|]). contradiction.
Qed.

Lemma join_range l : (0 <= join l < 2^(8 * Z.of_nat (List.length l)))%Z.
Proof.
  induction l as [|b l IH]; cbn [join List.length].
  - simpl. lia.
  - pose proof (B8.unsigned_range b) as R. change B8.modulus with 256%Z in R.
    rewrite Nat2Z.inj_succ, Z.mul_succ_r, Z.pow_add_r by lia.
    change (2^8)%Z with 256%Z. nia.
Qed.

Lemma field_range bs w : (0 <= field bs w < 2^64)%Z.
Proof.
  unfold field. set (l := firstn 8 (skipn (8*w) bs)).
  pose proof (join_range l) as R.
  assert (L : List.length l <= 8) by (unfold l; rewrite length_firstn; lia).
  assert (P : (2^(8 * Z.of_nat (List.length l)) <= 2^64)%Z)
    by (apply Z.pow_le_mono_r; lia).
  lia.
Qed.

Lemma flag_val bs lo hi w :
  (0 <= lo < 2^64)%Z -> (0 <= hi < 2^64)%Z ->
  I32.unsigned (item_val bs (Flag lo hi w)) = flag lo hi (field bs w).
Proof.
  intros Lo Hi. pose proof (field_range bs w) as Z.
  set (z := field bs w) in *.
  assert (Ez : word64 bs w = I64.repr z) by reflexivity.
  assert (Rz : I64.unsigned (I64.repr z) = z)
    by (apply I64.unsigned_repr; change I64.max_unsigned with (2^64-1)%Z; lia).
  assert (Rhi : I64.unsigned (I64.repr hi) = hi)
    by (apply I64.unsigned_repr; change I64.max_unsigned with (2^64-1)%Z; lia).
  assert (Rlo : (lo < 2^64)%Z -> I64.unsigned (I64.repr lo) = lo)
    by (intro; apply I64.unsigned_repr; change I64.max_unsigned with (2^64-1)%Z; lia).
  assert (LE : le_bit (word64 bs w) hi = if Z.leb z hi then I32.one else I32.zero).
  { unfold le_bit. rewrite Ez.
    change (app_relop (Relop_i (ROI_le SX_U)) (VAL_int64 (I64.repr z)) (VAL_int64 (I64.repr hi)))
      with (negb (I64.ltu (I64.repr hi) (I64.repr z))).
    unfold I64.ltu. rewrite Rz, Rhi.
    destruct (Coqlib.zlt hi z); destruct (Z.leb_spec z hi); try lia; reflexivity. }
  unfold item_val. destruct (Z.eqb_spec lo 0) as [->|Hlo].
  - rewrite LE. unfold flag. rewrite (proj2 (Z.leb_le 0 z)) by lia. cbn [andb].
    destruct (Z.leb z hi); reflexivity.
  - assert (GE : ge_bit (word64 bs w) lo = if Z.leb lo z then I32.one else I32.zero).
    { unfold ge_bit. rewrite Ez.
      destruct (Z.lt_ge_cases lo (2^64)) as [Small|Big].
      - change (app_relop (Relop_i (ROI_ge SX_U)) (VAL_int64 (I64.repr z)) (VAL_int64 (I64.repr lo)))
          with (negb (I64.ltu (I64.repr z) (I64.repr lo))).
        unfold I64.ltu. rewrite Rz, (Rlo Small).
        destruct (Coqlib.zlt z lo); destruct (Z.leb_spec lo z); try lia; reflexivity.
      - exfalso. lia. }
    rewrite LE, GE. unfold flag.
    destruct (Z.leb z hi), (Z.leb lo z); reflexivity.
Qed.

Lemma report_items bs :
  report (field bs) = List.map (fun it => I32.unsigned (item_val bs it)) items.
Proof.
  unfold items. cbn [List.map app].
  rewrite !flag_val by lia. reflexivity.
Qed.

Lemma response_items bs :
  response bs = List.map (fun it => B8.repr (I32.unsigned (item_val bs it))) items.
Proof. unfold response. rewrite report_items, map_map. reflexivity. Qed.

Lemma stack_two vs a b tail :
  v_to_e_list (vs ++ [a; b]) ++ tail = v_to_e_list vs ++ v_to_e a :: v_to_e b :: tail.
Proof. unfold v_to_e_list. rewrite map_app, <- app_assoc. reflexivity. Qed.

Definition pairs o vals := flat_map (fun v => [word o; word v]) vals.

Lemma stores_S n : stores (S n) = store8 n :: stores n.
Proof. unfold stores. rewrite seq_S, rev_app_distr. reflexivity. Qed.

Definition stored (ma : memaddr) (o : I32.int) vals
    {hfc : host_function_class} {memory : BlockUpdateMemory} (s t : store_record) :=
  untouched ma s t /\ exists before after,
    lookup_N (s_mems s) ma = Some before /\ lookup_N (s_mems t) ma = Some after /\
    meminst_type after = meminst_type before /\ mem_length after = mem_length before /\
    (forall i, i < List.length vals ->
      mem_lookup (offset o + N.of_nat i)%N (meminst_data after) =
        Some (B8.repr (I32.unsigned (nth i vals I32.zero)))) /\
    (forall x, (x < offset o \/ offset o + N.of_nat (List.length vals) <= x)%N ->
      mem_lookup x (meminst_data after) = mem_lookup x (meminst_data before)).

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* Termination.running_step specialized to a step that can update the store. *)
Lemma changing_step goal t hs s caller inner code next before i after :
  focus code = Some (before, AI_basic i, after) -> straight i ->
  reduce hs s inner code hs t inner next ->
  (forall hs' s' f' es', reduce hs s inner code hs' s' f' es' ->
     hs' = hs /\ s' = t /\ f' = inner /\ es' = next) ->
  finishes goal (running hs t caller inner next) ->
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


Lemma store8_code goal hs s t caller inner vs q i x tail :
  smem_store_packed s (f_inst inner) (offset q) (N.of_nat i) (VAL_int32 x) Tp_i8 = Some t ->
  finishes goal (running hs t caller inner (v_to_e_list vs ++ tail)) ->
  finishes goal (running hs s caller inner
    (v_to_e_list vs ++ i32_value q :: i32_value x :: AI_basic (store8 i) :: tail)).
Proof.
  intro W. eapply changing_step with (i := store8 i); [|exact I| |].
  - rewrite focus_values. reflexivity.
  - eapply r_label with (lh := LH_base vs tail)
      (es := [i32_value q; i32_value x; AI_basic (store8 i)]) (es' := []);
      try reflexivity.
    apply r_store_packed_success; [exact W|reflexivity].
  - intros hs' s' f' es' H.
    assert (F : focus (v_to_e_list vs ++ i32_value q :: i32_value x :: AI_basic (store8 i) :: tail) =
      Some (v_to_e_list vs ++ [i32_value q; i32_value x], AI_basic (store8 i), tail))
      by (rewrite focus_values; reflexivity).
    destruct (invert_step _ _ _ _ _ _ _ _ H _ _ _ F I)
      as (pre & pop & push & E & -> & [-> ->] & a & v & -> & M).
    apply app_two in E as (<- & X & Y). injection X as <-. injection Y as <-.
    cbn [memarg_offset store8] in M. rewrite W in M. destruct M as [-> ->]. repeat split.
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

Lemma push_value goal hs s caller inner vs v rest :
  finishes goal (running hs s caller inner (v_to_e_list (vs ++ [v]) ++ rest)) ->
  finishes goal (running hs s caller inner (v_to_e_list vs ++ v_to_e v :: rest)).
Proof. now rewrite stack_snoc. Qed.

Lemma guard_run (goal : state -> Prop) hs s caller inner args error test tail (P Q : Prop) :
  f_locs inner = List.map word args ->
  scoped (List.length args) test ->
  ((eval args test = I32.one /\ P) \/ (eval args test = I32.zero /\ Q)) ->
  (P -> goal (hs,s,caller,[i32_value (I32.repr error)])) ->
  (Q -> finishes goal (running hs s caller inner (to_e_list tail))) ->
  finishes goal (running hs s caller inner (to_e_list (guard error test ++ tail))).
Proof.
  intros Loc Sc D Bad Good.
  unfold guard, to_e_list. cbn [app List.map]. rewrite <- app_assoc. change (@seq.map) with (@List.map). cbn [List.map]. rewrite map_app.
  apply (eval_code _ hs s caller inner args test [word (I32.repr error)]);
    [exact Loc|exact Sc|].
  destruct D as [[E H]|[E H]]; rewrite E.
  - apply (branch_code _ hs s caller inner (I32.repr error) true).
    apply branch_result. now apply Bad.
  - apply (branch_code _ hs s caller inner (I32.repr error) false).
    apply drop_code. now apply Good.
Qed.

Lemma item_run goal hs s caller inner vs it m p bs rest :
  lookup_N (f_locs inner) 0%N = Some (word p) ->
  smem s (f_inst inner) = Some m ->
  (forall w, w < 11 ->
    load m (offset p) (N.of_nat (8*w)) 8%N = Some (firstn 8 (skipn (8*w) bs))) ->
  item_ok it ->
  finishes goal (running hs s caller inner
    (v_to_e_list (vs ++ [word (item_val bs it)]) ++ List.map AI_basic rest)) ->
  finishes goal (running hs s caller inner
    (v_to_e_list vs ++ List.map AI_basic (item_code it ++ rest))).
Proof.
  intros P M Loads Ok H.
  destruct it as [c|lo hi w].
  - rewrite stack_snoc in H. exact H.
  - cbn [item_ok] in Ok. specialize (Loads w Ok).
    pose (L := le_bit (word64 bs w) hi).
    unfold item_code, item_val in *. destruct (Z.eqb lo 0).
    + cbn [app List.map].
      apply (local_get_code _ (step _) hs s caller inner vs 0%N (word p)); [exact P|].
      apply (load_code _ hs s caller inner vs p (N.of_nat (8*w)) m (firstn 8 (skipn (8*w) bs)));
        [exact M|exact Loads|].
      apply (rel64_code _ hs s caller inner vs (word64 bs w) (I64.repr hi) (ROI_le SX_U)).
      rewrite stack_snoc in H. exact H.
    + cbn [app List.map].
      apply (local_get_code _ (step _) hs s caller inner vs 0%N (word p)); [exact P|].
      apply (load_code _ hs s caller inner vs p (N.of_nat (8*w)) m (firstn 8 (skipn (8*w) bs)));
        [exact M|exact Loads|].
      apply (rel64_code _ hs s caller inner vs (word64 bs w) (I64.repr hi) (ROI_le SX_U)).
      apply (push_value _ hs s caller inner vs (word L)).
      apply (local_get_code _ (step _) hs s caller inner (vs ++ [word L]) 0%N (word p)); [exact P|].
      apply (load_code _ hs s caller inner (vs ++ [word L]) p (N.of_nat (8*w)) m
        (firstn 8 (skipn (8*w) bs))); [exact M|exact Loads|].
      apply (rel64_code _ hs s caller inner (vs ++ [word L]) (word64 bs w) (I64.repr lo) (ROI_ge SX_U)).
      rewrite stack_snoc.
      apply (binop_i32_code _ hs s caller inner vs L (ge_bit (word64 bs w) lo) BOI_and
        (I32.and L (ge_bit (word64 bs w) lo))); [reflexivity|].
      rewrite stack_snoc in H. exact H.
Qed.

Lemma pushes_run goal hs s caller inner its m p o bs rest :
  lookup_N (f_locs inner) 0%N = Some (word p) ->
  lookup_N (f_locs inner) 2%N = Some (word o) ->
  smem s (f_inst inner) = Some m ->
  (forall w, w < 11 ->
    load m (offset p) (N.of_nat (8*w)) 8%N = Some (firstn 8 (skipn (8*w) bs))) ->
  Forall item_ok its ->
  forall vs,
  finishes goal (running hs s caller inner
    (v_to_e_list (vs ++ pairs o (List.map (item_val bs) its)) ++ List.map AI_basic rest)) ->
  finishes goal (running hs s caller inner
    (v_to_e_list vs ++ List.map AI_basic (pushes its ++ rest))).
Proof.
  intros P O M Loads Ok. unfold pushes, pairs.
  induction Ok as [|it its Hit Hits IH]; intros vs H.
  - cbn [flat_map List.map app] in *. rewrite app_nil_r in H. exact H.
  - cbn [flat_map]. rewrite <- app_assoc. cbn [app List.map].
    apply (local_get_code _ (step _) hs s caller inner vs 2%N (word o)); [exact O|].
    apply (push_value _ hs s caller inner vs (word o)).
    apply (item_run _ hs s caller inner (vs ++ [word o]) it m p bs);
      [exact P|exact M|exact Loads|exact Hit|].
    apply IH. rewrite <- !app_assoc. cbn [app].
    cbn [List.map flat_map app] in H. exact H.
Qed.

Lemma stores_run goal hs caller inner pre o ma rest vals :
  forall s m,
  inst_mems (f_inst inner) = [ma] -> lookup_N (s_mems s) ma = Some m ->
  (offset o + 32 <= mem_length m)%N -> List.length vals <= 32 ->
  (forall t, stored ma o vals s t ->
    finishes goal (running hs t caller inner (v_to_e_list pre ++ List.map AI_basic rest))) ->
  finishes goal (running hs s caller inner
    (v_to_e_list (pre ++ pairs o vals) ++ List.map AI_basic (stores (List.length vals) ++ rest))).
Proof.
  induction vals as [|x vals IH] using rev_ind; intros s m Mi Ms B Len K.
  - unfold pairs, stores. cbn [flat_map seq rev List.map app List.length].
    rewrite app_nil_r. apply K. unfold stored, untouched.
    split; [repeat split; intros; reflexivity|].
    exists m, m. split; [exact Ms|]. split; [exact Ms|]. split; [reflexivity|].
    split; [reflexivity|]. split; [intros i Hi; cbn in Hi; lia|]. intros; reflexivity.
  - rewrite length_app in *. cbn [List.length] in *. rewrite Nat.add_1_r, stores_S.
    assert (Pv : pairs o (vals ++ [x]) = pairs o vals ++ [word o; word x])
      by (unfold pairs; rewrite flat_map_app; reflexivity).
    rewrite Pv, app_assoc, stack_two. cbn [app List.map].
    set (n := List.length vals) in *.
    destruct (store_byte s (f_inst inner) ma m (offset o) (N.of_nat n) x Mi Ms ltac:(lia))
      as (t & m' & S & U & Mt & T & Lm & At & Other).
    apply (store8_code _ hs s t caller inner (pre ++ pairs o vals) o n x); [exact S|].
    apply (IH t m' Mi Mt); [rewrite Lm; exact B|lia|].
    intros t' (U' & before & after & Bt & At' & Ty & Le & In & Out).
    rewrite Mt in Bt. injection Bt as <-.
    apply K. split; [exact (untouched_trans _ _ _ _ U U')|].
    exists m, after. split; [exact Ms|]. split; [exact At'|].
    split; [congruence|]. split; [congruence|]. split.
    + intros i Hi. rewrite length_app in Hi. cbn [List.length] in Hi.
      destruct (Nat.lt_ge_cases i n) as [Lt|Ge].
      * rewrite app_nth1 by exact Lt. exact (In i Lt).
      * assert (i = n) as -> by lia.
        rewrite app_nth2 by lia. rewrite Nat.sub_diag. cbn [nth].
        rewrite Out by (fold n; lia). exact At.
    + intros y Hy. rewrite length_app in Hy. cbn [List.length] in Hy.
      rewrite Out by (fold n; lia). apply Other. lia.
Qed.

Lemma parameters_run hs s caller a inst ma m p l q n r k :
  lookup_N (s_funcs s) a = Some (FC_func_native signature inst parameters_function) ->
  inst_mems inst = [ma] -> lookup_N (s_mems s) ma = Some m ->
  mem_length m = (2^32)%N ->
  finishes
    (fun final => exists t result,
      final = (hs, t, caller, v_to_e_list [word result]) /\
      outcome ma p l q n r k s t result)
    (hs,s,caller,v_to_e_list [word p;word l;word q;word n;word r;word k] ++ [AI_invoke a]).
Proof.
  intros Ha Mi Ms Ml.
  eapply (native_call _ (step _)) with
    (args := [word p;word l;word q;word n;word r;word k]) (defaults := []);
    [exact Ha|reflexivity|reflexivity|].
  apply (guard_run _ hs s caller _ [p;l;q;n;r;k] (-2) (zero valid) _
     (~ regions p l q n r k) (regions p l q n r k)).
  - reflexivity.
  - vm_compute. repeat split; lia.
  - change ((calc Eq (eval [p;l;q;n;r;k] valid) I32.zero = I32.one /\ ~ regions p l q n r k) \/
           (calc Eq (eval [p;l;q;n;r;k] valid) I32.zero = I32.zero /\ regions p l q n r k)).
    destruct (valid_ok p l q n r k) as [[E V]|[E V]]; rewrite E; [right|left]; now split.
  - intro H. exists s,(I32.repr (-2)). split; [reflexivity|]. left. auto.
  - intro V.
    apply (guard_run _ hs s caller _ [p;l;q;n;r;k] (-1) short _
      (I32.unsigned n < 32)%Z (32 <= I32.unsigned n)%Z).
    + reflexivity.
    + vm_compute. repeat split; lia.
    + destruct (less n (I32.repr 32)) as [[E H]|[E H]];
        change (I32.unsigned (I32.repr 32)) with 32%Z in H;
        [left|right]; split; try exact E; lia.
    + intro H. exists s,(I32.repr (-1)). split; [reflexivity|]. right; left. auto.
    + intro H.
      assert (Bp : (offset p + 88 <= mem_length m)%N).
      { destruct V as (L & [_ P] & _). unfold offset. rewrite Ml. lia. }
      assert (Bq : (offset q + 32 <= mem_length m)%N).
      { destruct V as (_ & _ & [_ Q] & _). unfold offset. rewrite Ml. lia. }
      destruct (slice_exists m (offset p) 88 Bp) as (bs & Lb & Sb).
      assert (Loads : forall w, w < 11 ->
        load m (offset p) (N.of_nat (8*w)) 8%N = Some (firstn 8 (skipn (8*w) bs)))
        by (intros w Hw; exact (read_field m (offset p) bs w Lb Sb Bp Hw)).
      assert (M : smem s inst = Some m) by (unfold smem; rewrite Mi; exact Ms).
      unfold to_e_list. change (@seq.map) with (@List.map).
      change (List.map AI_basic (pushes items ++ stores 32 ++
        [BI_const_num (VAL_int32 (I32.repr 32))])) with
        (v_to_e_list [] ++ List.map AI_basic (pushes items ++ stores 32 ++
          [BI_const_num (VAL_int32 (I32.repr 32))])).
      apply (pushes_run _ hs s caller _ items m p q bs _);
        [reflexivity|reflexivity|exact M|exact Loads|exact items_ok|].
      apply (stores_run _ hs caller _ [] q ma _ (List.map (item_val bs) items) s m);
        [exact Mi|exact Ms|exact Bq|cbn; lia|].
      intros t St.
      apply (returned _ (step _) hs t caller _ (word (I32.repr 32))).
      intro Hstop. apply done; [|exact Hstop].
      exists t, (I32.repr 32). split; [reflexivity|]. right; right.
      split; [exact V|]. split; [lia|]. split; [reflexivity|].
      destruct St as ((F & Tb & G & El & D & Len & Oth) & before & after & Bs & At & Ty & Le & In & Out).
      rewrite Ms in Bs. injection Bs as <-.
      unfold written. do 7 (split; [assumption|]).
      exists m, after, bs. split; [exact Ms|]. split; [exact At|]. split; [exact Ty|].
      split; [exact Le|]. split; [exact (slice_read m (offset p) bs 88 Lb Sb)|].
      split; [exact Lb|]. split.
      * apply slice_read; [reflexivity|]. intros i Hi.
        change (List.length (response bs)) with 32 in Hi.
        fold (offset q). rewrite (In i ltac:(rewrite length_map; cbn; lia)).
        rewrite response_items, nth_error_map.
        rewrite (nth_error_nth' items (Const 0)) by (cbn; lia).
        cbn [option_map]. f_equal. f_equal. f_equal.
        change I32.zero with (item_val bs (Const 0)). apply map_nth.
      * intros x Hx. apply Out. rewrite length_map. change (List.length items) with 32.
        unfold offset. pose proof (I32.unsigned_range q). lia.
Qed.
End Execution.

Theorem parameters_accepted : ProtocolContract.parameters protocol_bytes.
Proof.
  exists protocol_module. split; [exact module_parses|]. split.
  - repeat split.
    + intros i fn [E|[]] F. injection E; intros; subst.
      cbn in F. injection F as <-. exact body_fixed.
    + exists 0%N, parameters_function. repeat split. now left.
  - intros hfc memory runtime. split.
    + pose (inst := Build_moduleinst [signature] [0%N] [] [0%N] [] [] [] []).
      pose (m := Build_meminst limits4G (mem_make (2^32)%N)).
      exists (Build_store_record [FC_func_native signature inst parameters_function]
                 [] [m] [] [] []), inst, 0%N, 0%N.
      split; [reflexivity|]. split.
      * constructor; [exists signature; now split|constructor].
      * split; [reflexivity|]. split.
        -- exists m. split; [reflexivity|]. split; [reflexivity|].
           exact (mem_make_length (2^32)%N).
        -- exists 0%N. split; [now left|reflexivity].
    + intros s inst a ma (_ & Own & Mi & (m & Ms & _ & Ml) & i & Export & Addr) hs caller p l q n r k.
      destruct Export as [E|[]]. injection E; intros; subst.
      destruct (inst_funcs inst) as [|a0 fs] eqn:Fs; [inversion Own|].
      inversion Own as [| fn addr rest other Entry Rest]; subst.
      cbn in Addr. injection Addr as ->.
      destruct Entry as (ty & Ty & Fn). cbn in Ty. injection Ty as <-.
      exact (parameters_run hs s caller a inst ma m p l q n r k Fn Mi Ms Ml).
Qed.
