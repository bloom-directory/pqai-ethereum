From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From PQAI Require Import Steps Determinacy Termination ArtifactBytes.
From Specs Require Import FieldEContract.
Import ListNotations.
Local Open Scope list_scope.

From PQAI Require Import FieldESteps.
From PQAI Require Import FieldEGuards FieldEMemory.
From PQAI Require FieldK.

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
  intro W. eapply changing_step with (i := write64 off); [|exact I| |].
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
End Execution.
Definition copy_body :=
  [BI_local_get 2%N; BI_local_get 0%N; read64 0%N;
   BI_local_get 2%N; BI_local_get 0%N; read64 8%N;
   BI_local_get 2%N; BI_local_get 0%N; read64 16%N;
   write64 16%N; write64 8%N; write64 0%N;
   BI_const_num (VAL_int32 (I32.repr 24))].

Definition guard error test :=
  BI_const_num (VAL_int32 (I32.repr error)) ::
    (compile test ++ [BI_br_if 0%N; BI_drop]).

Definition codec_function :=
  Build_module_func 1%N [] (guard (-2) (zero valid) ++ guard (-1) short ++ copy_body).

(* Addition checks both inputs against out and scratch with the codec's
   layout rules, then checks the inputs against each other. Arguments are
   left, left_len, right, right_len, out, out_len, scratch, scratch_len. *)
Definition layout (a b c d e f : N) :=
  let p := Get a in let m := Get b in
  let q := Get c in let n := Get d in
  let r := Get e in let k := Get f in
  let v := Bin Eq m (Lit 24) in
  let v := Bin Band v (fits p m) in
  let v := Bin Band v (fits q n) in
  let v := Bin Band v (fits r k) in
  let v := Bin Band v (apart p m q n) in
  let v := Bin Band v (apart p m r k) in
  Bin Band v (apart q n r k).
Definition add_valid :=
  Bin Band (Bin Band (layout 0 1 4 5 6 7) (layout 2 3 4 5 6 7))
    (apart (Get 0%N) (Get 1%N) (Get 2%N) (Get 3%N)).
Definition add_short := Bin Lt (Get 5%N) (Lit 24).

Definition xor64 := BI_binop T_i64 (Binop_i BOI_xor).
Definition add_body :=
  [BI_local_get 4%N; BI_local_get 0%N; read64 0%N; BI_local_get 2%N; read64 0%N; xor64;
   BI_local_get 4%N; BI_local_get 0%N; read64 8%N; BI_local_get 2%N; read64 8%N; xor64;
   BI_local_get 4%N; BI_local_get 0%N; read64 16%N; BI_local_get 2%N; read64 16%N; xor64;
   write64 16%N; write64 8%N; write64 0%N;
   BI_const_num (VAL_int32 (I32.repr 24))].

Definition add_function :=
  Build_module_func 2%N [] (guard (-2) (zero add_valid) ++ guard (-1) add_short ++ add_body).

Definition e_module :=
  Build_module [FieldKContract.signature; signature; add_signature]
    [codec_function; add_function] [] [] [] [] [] None
    [memory_import; k_add_import 0%N]
    [Build_module_export (list_byte_of_string "e_codec") (MED_func 1%N);
     Build_module_export (list_byte_of_string "e_add") (MED_func 2%N)].

(* This equality checks the guard compilations and the memory offsets
   against the actual bytes emitted by wasm-tools. *)
Lemma module_parses : run_parse_module e_bytes = Some e_module.
Proof. vm_compute. reflexivity. Qed.

Lemma layout_ok args a b c d e f :
  decides (eval args (layout a b c d e f))
    (regions (eval args (Get a)) (eval args (Get b)) (eval args (Get c))
             (eval args (Get d)) (eval args (Get e)) (eval args (Get f))).
Proof.
  pose proof (both _ _ _ _ (both _ _ _ _ (both _ _ _ _
    (both _ _ _ _ (both _ _ _ _ (both _ _ _ _ (equal (eval args (Get b)) (I32.repr 24))
      (fits_ok args (Get a) (Get b))) (fits_ok args (Get c) (Get d)))
      (fits_ok args (Get e) (Get f)))
      (apart_ok args (Get a) (Get b) (Get c) (Get d)))
      (apart_ok args (Get a) (Get b) (Get e) (Get f)))
      (apart_ok args (Get c) (Get d) (Get e) (Get f))) as H.
  change (I32.unsigned (I32.repr 24)) with 24%Z in H.
  unfold decides, regions. unfold decides in H.
  destruct H as [[E T]|[E T]]; [left|right]; split; try exact E; tauto.
Qed.

Lemma add_valid_ok p pl q ql o n r k :
  decides (eval [p;pl;q;ql;o;n;r;k] add_valid) (add_regions p pl q ql o n r k).
Proof.
  set (args := [p;pl;q;ql;o;n;r;k]).
  pose proof (both _ _ _ _ (both _ _ _ _ (layout_ok args 0 1 4 5 6 7) (layout_ok args 2 3 4 5 6 7))
    (apart_ok args (Get 0%N) (Get 1%N) (Get 2%N) (Get 3%N))) as H.
  unfold decides, add_regions. unfold decides in H.
  destruct H as [[E T]|[E T]]; [left|right]; split; try exact E;
    unfold args in T; cbn [eval nth N.to_nat Pos.to_nat] in T; tauto.
Qed.

(* Load all six words before the first store, so the result depends only
   on the initial memory even before disjointness is used. *)
Lemma add_transfer {hfc : host_function_class} {memory : BlockUpdateMemory}
    s inst ma m p q o :
  inst_mems inst = [ma] -> lookup_N (s_mems s) ma = Some m ->
  (offset p + 24 <= mem_length m)%N ->
  (offset q + 24 <= mem_length m)%N ->
  (offset o + 24 <= mem_length m)%N ->
  exists a b c a' b' c' t1 t2 t,
    load m (offset p) 0%N 8%N = Some a /\
    load m (offset p) 8%N 8%N = Some b /\
    load m (offset p) 16%N 8%N = Some c /\
    load m (offset q) 0%N 8%N = Some a' /\
    load m (offset q) 8%N 8%N = Some b' /\
    load m (offset q) 16%N 8%N = Some c' /\
    smem_store s inst (offset o) 16%N
      (VAL_int64 (I64.xor (limb_value c) (limb_value c'))) T_i64 = Some t1 /\
    smem_store t1 inst (offset o) 8%N
      (VAL_int64 (I64.xor (limb_value b) (limb_value b'))) T_i64 = Some t2 /\
    smem_store t2 inst (offset o) 0%N
      (VAL_int64 (I64.xor (limb_value a) (limb_value a'))) T_i64 = Some t /\
    add_written ma p q o s t.
Proof.
  intros Mi Ms P Q O.
  destruct (read_word m (offset p) 0%N ltac:(lia)) as (a & La & Ra & A).
  destruct (read_word m (offset p) 8%N ltac:(lia)) as (b & Lb & Rb & B).
  destruct (read_word m (offset p) 16%N ltac:(lia)) as (c & Lc & Rc & C).
  destruct (read_word m (offset q) 0%N ltac:(lia)) as (a' & La' & Ra' & A').
  destruct (read_word m (offset q) 8%N ltac:(lia)) as (b' & Lb' & Rb' & B').
  destruct (read_word m (offset q) 16%N ltac:(lia)) as (c' & Lc' & Rc' & C').
  destruct (store_word s inst ma m (offset o) 16%N
      (I64.xor (limb_value c) (limb_value c')) Mi Ms ltac:(lia))
    as (t1 & m1 & S1 & U1 & M1 & T1 & L1 & W1 & O1).
  destruct (store_word t1 inst ma m1 (offset o) 8%N
      (I64.xor (limb_value b) (limb_value b')) Mi M1 ltac:(lia))
    as (t2 & m2 & S2 & U2 & M2 & T2 & L2 & W2 & O2).
  destruct (store_word t2 inst ma m2 (offset o) 0%N
      (I64.xor (limb_value a) (limb_value a')) Mi M2 ltac:(lia))
    as (t & m3 & S3 & U3 & M3 & T3 & L3 & W3 & O3).
  exists a,b,c,a',b',c',t1,t2,t. do 9 (split; [assumption|]).
  destruct (untouched_trans _ _ _ _ U1 (untouched_trans _ _ _ _ U2 U3))
    as (F & D & G & E & Data & Len & Other).
  unfold add_written. do 7 (split; [assumption|]).
  exists m,m3,(a ++ b ++ c),(a' ++ b' ++ c'),
    (Build_E (limb_value a) (limb_value b) (limb_value c)),
    (Build_E (limb_value a') (limb_value b') (limb_value c')).
  split; [exact Ms|]. split; [exact M3|]. split; [congruence|]. split; [congruence|].
  fold (offset p) (offset q) (offset o). rewrite N.add_0_r in Ra,Ra',W3.
  split.
  { apply slice_read; [now rewrite !length_app, La, Lb, Lc|].
    apply slice_app; [exact Ra|]. rewrite La. apply slice_app; [exact Rb|].
    rewrite Lb. replace (offset p + N.of_nat 8 + N.of_nat 8)%N with (offset p + 16)%N by lia.
    exact Rc. }
  split.
  { apply slice_read; [now rewrite !length_app, La', Lb', Lc'|].
    apply slice_app; [exact Ra'|]. rewrite La'. apply slice_app; [exact Rb'|].
    rewrite Lb'. replace (offset q + N.of_nat 8 + N.of_nat 8)%N with (offset q + 16)%N by lia.
    exact Rc'. }
  split; [now apply decoded|]. split; [now apply decoded|]. split.
  - change (read_bytes m3 (offset o) 24 = Some
      (limb_bytes (I64.xor (limb_value a) (limb_value a')) ++
       limb_bytes (I64.xor (limb_value b) (limb_value b')) ++
       limb_bytes (I64.xor (limb_value c) (limb_value c')))).
    apply slice_read; [reflexivity|]. apply slice_app; [exact W3|].
    change (N.of_nat (List.length (limb_bytes (I64.xor (limb_value a) (limb_value a'))))) with 8%N.
    apply slice_app.
    + intros i Hi. change (i < 8) in Hi.
      rewrite O3 by lia. apply W2. exact Hi.
    + change (N.of_nat (List.length (limb_bytes (I64.xor (limb_value b) (limb_value b'))))) with 8%N.
      replace (offset o + 8 + 8)%N with (offset o + 16)%N by lia.
      intros i Hi. change (i < 8) in Hi. rewrite O3, O2 by lia. apply W1. exact Hi.
  - intros i Hi. pose proof (I32.unsigned_range o).
    unfold offset in O1,O2,O3. rewrite O3, O2, O1 by lia. reflexivity.
Qed.

Section Run.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Lemma copy_run (goal : state -> Prop) hs s caller inner p q ma m :
  lookup_N (f_locs inner) 0%N = Some (word p) ->
  lookup_N (f_locs inner) 2%N = Some (word q) ->
  inst_mems (f_inst inner) = [ma] -> lookup_N (s_mems s) ma = Some m ->
  (offset p + 24 <= mem_length m)%N ->
  (offset q + 24 <= mem_length m)%N ->
  (forall t, written ma p q s t -> goal (hs,t,caller,[i32_value (I32.repr 24)])) ->
  finishes goal (running hs s caller inner (to_e_list copy_body)).
Proof.
  intros P Q Mi Ms BP BQ Hgoal.
  destruct (transfer s (f_inst inner) ma m p q Mi Ms BP BQ)
    as (a & b & c & t1 & t2 & t & A & B & C & S1 & S2 & S3 & W).
  assert (M : smem s (f_inst inner) = Some m) by (unfold smem; rewrite Mi; exact Ms).
  pose (v := word q).
  apply (local_get_code _ (step _) hs s caller inner [] 2%N v); [exact Q|].
  apply (local_get_code _ (step _) hs s caller inner [v] 0%N (word p)); [exact P|].
  apply (load_code _ hs s caller inner [v] p 0%N m a); [exact M|exact A|].
  apply (local_get_code _ (step _) hs s caller inner [v;wide a] 2%N v); [exact Q|].
  apply (local_get_code _ (step _) hs s caller inner [v;wide a;v] 0%N (word p)); [exact P|].
  apply (load_code _ hs s caller inner [v;wide a;v] p 8%N m b); [exact M|exact B|].
  apply (local_get_code _ (step _) hs s caller inner [v;wide a;v;wide b] 2%N v); [exact Q|].
  apply (local_get_code _ (step _) hs s caller inner [v;wide a;v;wide b;v] 0%N (word p)); [exact P|].
  apply (load_code _ hs s caller inner [v;wide a;v;wide b;v] p 16%N m c); [exact M|exact C|].
  apply (store_code _ hs s t1 caller inner [v;wide a;v;wide b] q 16%N (limb_value c)); [exact S1|].
  apply (store_code _ hs t1 t2 caller inner [v;wide a] q 8%N (limb_value b)); [exact S2|].
  apply (store_code _ hs t2 t caller inner [] q 0%N (limb_value a)); [exact S3|].
  apply (returned _ (step _) hs t caller inner (word (I32.repr 24))).
  intro Hstop. apply done; [exact (Hgoal t W)|exact Hstop].
Qed.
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

Lemma add_copy_run (goal : state -> Prop) hs s caller inner p q o ma m :
  lookup_N (f_locs inner) 0%N = Some (word p) ->
  lookup_N (f_locs inner) 2%N = Some (word q) ->
  lookup_N (f_locs inner) 4%N = Some (word o) ->
  inst_mems (f_inst inner) = [ma] -> lookup_N (s_mems s) ma = Some m ->
  (offset p + 24 <= mem_length m)%N ->
  (offset q + 24 <= mem_length m)%N ->
  (offset o + 24 <= mem_length m)%N ->
  (forall t, add_written ma p q o s t -> goal (hs,t,caller,[i32_value (I32.repr 24)])) ->
  finishes goal (running hs s caller inner (to_e_list add_body)).
Proof.
  intros P Q O Mi Ms BP BQ BO Hgoal.
  destruct (add_transfer s (f_inst inner) ma m p q o Mi Ms BP BQ BO)
    as (a & b & c & a' & b' & c' & t1 & t2 & t & A & B & C & A' & B' & C' & S1 & S2 & S3 & W).
  assert (M : smem s (f_inst inner) = Some m) by (unfold smem; rewrite Mi; exact Ms).
  pose (v := word o).
  pose (x0 := VAL_num (VAL_int64 (I64.xor (limb_value a) (limb_value a')))).
  pose (x1 := VAL_num (VAL_int64 (I64.xor (limb_value b) (limb_value b')))).
  apply (local_get_code _ (step _) hs s caller inner [] 4%N v); [exact O|].
  apply (local_get_code _ (step _) hs s caller inner [v] 0%N (word p)); [exact P|].
  apply (load_code _ hs s caller inner [v] p 0%N m a); [exact M|exact A|].
  apply (local_get_code _ (step _) hs s caller inner [v;wide a] 2%N (word q)); [exact Q|].
  apply (load_code _ hs s caller inner [v;wide a] q 0%N m a'); [exact M|exact A'|].
  apply (binop_i64_code _ (step _) hs s caller inner [v] (limb_value a) (limb_value a') BOI_xor
    (I64.xor (limb_value a) (limb_value a'))); [reflexivity|].
  apply (local_get_code _ (step _) hs s caller inner [v;x0] 4%N v); [exact O|].
  apply (local_get_code _ (step _) hs s caller inner [v;x0;v] 0%N (word p)); [exact P|].
  apply (load_code _ hs s caller inner [v;x0;v] p 8%N m b); [exact M|exact B|].
  apply (local_get_code _ (step _) hs s caller inner [v;x0;v;wide b] 2%N (word q)); [exact Q|].
  apply (load_code _ hs s caller inner [v;x0;v;wide b] q 8%N m b'); [exact M|exact B'|].
  apply (binop_i64_code _ (step _) hs s caller inner [v;x0;v] (limb_value b) (limb_value b') BOI_xor
    (I64.xor (limb_value b) (limb_value b'))); [reflexivity|].
  apply (local_get_code _ (step _) hs s caller inner [v;x0;v;x1] 4%N v); [exact O|].
  apply (local_get_code _ (step _) hs s caller inner [v;x0;v;x1;v] 0%N (word p)); [exact P|].
  apply (load_code _ hs s caller inner [v;x0;v;x1;v] p 16%N m c); [exact M|exact C|].
  apply (local_get_code _ (step _) hs s caller inner [v;x0;v;x1;v;wide c] 2%N (word q)); [exact Q|].
  apply (load_code _ hs s caller inner [v;x0;v;x1;v;wide c] q 16%N m c'); [exact M|exact C'|].
  apply (binop_i64_code _ (step _) hs s caller inner [v;x0;v;x1;v] (limb_value c) (limb_value c') BOI_xor
    (I64.xor (limb_value c) (limb_value c'))); [reflexivity|].
  apply (store_code _ hs s t1 caller inner [v;x0;v;x1] o 16%N
    (I64.xor (limb_value c) (limb_value c'))); [exact S1|].
  apply (store_code _ hs t1 t2 caller inner [v;x0] o 8%N
    (I64.xor (limb_value b) (limb_value b'))); [exact S2|].
  apply (store_code _ hs t2 t caller inner [] o 0%N
    (I64.xor (limb_value a) (limb_value a'))); [exact S3|].
  apply (returned _ (step _) hs t caller inner (word (I32.repr 24))).
  intro Hstop. apply done; [exact (Hgoal t W)|exact Hstop].
Qed.

Lemma add_run hs s caller a inst ma m p pl q ql o n r k :
  lookup_N (s_funcs s) a = Some (FC_func_native add_signature inst add_function) ->
  inst_mems inst = [ma] -> lookup_N (s_mems s) ma = Some m ->
  mem_length m = (2^32)%N ->
  finishes
    (fun final => exists t result,
      final = (hs, t, caller, v_to_e_list [word result]) /\
      add_outcome ma p pl q ql o n r k s t result)
    (hs,s,caller,v_to_e_list (List.map word [p;pl;q;ql;o;n;r;k]) ++ [AI_invoke a]).
Proof.
  intros Ha Mi Ms Ml.
  eapply (native_call _ (step _)) with
    (args := List.map word [p;pl;q;ql;o;n;r;k]) (defaults := []);
    [exact Ha|reflexivity|reflexivity|].
  apply (guard_run _ hs s caller _ [p;pl;q;ql;o;n;r;k] (-2) (zero add_valid) _
     (~ add_regions p pl q ql o n r k) (add_regions p pl q ql o n r k)).
  - reflexivity.
  - vm_compute. repeat split; lia.
  - change ((calc Eq (eval [p;pl;q;ql;o;n;r;k] add_valid) I32.zero = I32.one /\
             ~ add_regions p pl q ql o n r k) \/
           (calc Eq (eval [p;pl;q;ql;o;n;r;k] add_valid) I32.zero = I32.zero /\
             add_regions p pl q ql o n r k)).
    destruct (add_valid_ok p pl q ql o n r k) as [[E V]|[E V]]; rewrite E; [right|left]; now split.
  - intro H. exists s,(I32.repr (-2)). split; [reflexivity|]. left. auto.
  - intro V.
    apply (guard_run _ hs s caller _ [p;pl;q;ql;o;n;r;k] (-1) add_short _
      (I32.unsigned n < 24)%Z (24 <= I32.unsigned n)%Z).
    + reflexivity.
    + vm_compute. repeat split; lia.
    + destruct (less n (I32.repr 24)) as [[E H]|[E H]];
        change (I32.unsigned (I32.repr 24)) with 24%Z in H;
        [left|right]; split; try exact E; lia.
    + intro H. exists s,(I32.repr (-1)). split; [reflexivity|]. right; left. auto.
    + intro H. apply (add_copy_run _ hs s caller _ p q o ma m);
        [reflexivity|reflexivity|reflexivity|exact Mi|exact Ms| | | |].
      * destruct V as ((L & [_ P] & _) & _). unfold offset. rewrite Ml. lia.
      * destruct V as (_ & (L & [_ Q] & _) & _). unfold offset. rewrite Ml. lia.
      * destruct V as ((_ & _ & [_ O] & _) & _). unfold offset. rewrite Ml. lia.
      * intros t W. exists t,(I32.repr 24). split; [reflexivity|].
        right; right. auto.
Qed.

Lemma codec_run hs s caller a inst ma m p l q n r k :
  lookup_N (s_funcs s) a = Some (FC_func_native signature inst codec_function) ->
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
      (I32.unsigned n < 24)%Z (24 <= I32.unsigned n)%Z).
    + reflexivity.
    + vm_compute. repeat split; lia.
    + destruct (less n (I32.repr 24)) as [[E H]|[E H]];
        change (I32.unsigned (I32.repr 24)) with 24%Z in H;
        [left|right]; split; try exact E; lia.
    + intro H. exists s,(I32.repr (-1)). split; [reflexivity|]. right; left. auto.
    + intro H. apply (copy_run _ hs s caller _ p q ma m);
        [reflexivity|reflexivity|exact Mi|exact Ms| | |].
      * destruct V as (L & [_ P] & _). unfold offset. rewrite Ml. lia.
      * destruct V as (_ & _ & [_ Q] & _). unfold offset. rewrite Ml. lia.
      * intros t W. exists t,(I32.repr 24). split; [reflexivity|].
        right; right. auto.
Qed.
End Run.

(* One store links E to an instance of K. Every K function and both E
   exports are native closures, and the shared memory has 4 GiB. *)
Definition k_inst := Build_moduleinst [FieldKContract.signature; FieldKContract.square_signature]
  [0%N; 1%N; 2%N] [] [] [] [] [] [].
Definition e_inst := Build_moduleinst [FieldKContract.signature; signature; add_signature]
  [0%N; 3%N; 4%N] [] [0%N] [] [] [] [].

Section Witness.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition witness_mem := Build_meminst limits4G (mem_make (2^32)%N).
Definition witness := Build_store_record
  [FC_func_native FieldKContract.signature k_inst FieldK.add_function;
   FC_func_native FieldKContract.signature k_inst FieldK.mul_function;
   FC_func_native FieldKContract.square_signature k_inst FieldK.square_function;
   FC_func_native signature e_inst codec_function;
   FC_func_native add_signature e_inst add_function]
  [] [witness_mem] [] [] [].

Lemma witness_linked label i a :
  exported_as label e_module i -> lookup_N (inst_funcs e_inst) i = Some a ->
  linked label e_module witness e_inst a 0%N.
Proof.
  intros Export Addr.
  split; [reflexivity|]. split.
  - exists [0%N], [3%N; 4%N]. split; [reflexivity|]. split.
    + constructor; [|constructor].
      exists (FC_func_native FieldKContract.signature k_inst FieldK.add_function).
      split; reflexivity.
    + constructor; [exists signature; now split|].
      constructor; [exists add_signature; now split|constructor].
  - split; [reflexivity|]. split.
    + exists witness_mem. split; [reflexivity|]. split; [reflexivity|].
      exact (mem_make_length (2^32)%N).
    + exists i. split; assumption.
Qed.

(* Any linking of e_module has one imported function, then the two
   closures that the module declares, in order. *)
Lemma linked_closure label s inst a ma i :
  linked label e_module s inst a ma -> exported_as label e_module i ->
  exists ty fn, lookup_N (mod_funcs e_module) (i - 1) = Some fn /\
    lookup_N (mod_types e_module) (modfunc_type fn) = Some ty /\
    (i = 1 \/ i = 2)%N /\
    lookup_N (s_funcs s) a = Some (FC_func_native ty inst fn) /\
    inst_mems inst = [ma] /\
    exists m, lookup_N (s_mems s) ma = Some m /\ mem_length m = (2^32)%N.
Proof.
  intros (_ & (imports & own & Func & Imports & Own) & Mi & (m & Ms & _ & Ml) & j & Export & Addr) Here.
  inversion Imports as [| ty0 x0 tys0 xs0 _ Rest]; subst. inversion Rest; subst.
  inversion Own as [| fn1 y1 fns1 ys1 E1 Rest1]; subst.
  inversion Rest1 as [| fn2 y2 fns2 ys2 E2 Rest2]; subst.
  inversion Rest2; subst.
  rewrite Func in Addr.
  assert (Hj : j = 1%N \/ j = 2%N).
  { destruct Export as [E|[E|[]]]; injection E as _ <-; auto. }
  assert (Hi : i = 1%N \/ i = 2%N).
  { destruct Here as [E|[E|[]]]; injection E as _ <-; auto. }
  assert (Same : i = j).
  { destruct Export as [E|[E|[]]]; destruct Here as [F|[F|[]]];
      injection E as En <-; injection F as Fn <-; try reflexivity;
      rewrite <- Fn in En; vm_compute in En; discriminate. }
  subst j.
  destruct Hi as [-> | ->]; cbn in Addr; injection Addr as ->.
  - destruct E1 as (ty & Ty & Fn). exists ty, codec_function.
    repeat split; auto. exists m. auto.
  - destruct E2 as (ty & Ty & Fn). exists ty, add_function.
    repeat split; auto. exists m. auto.
Qed.
End Witness.

Theorem codec_accepted : FieldEContract.codec e_bytes.
Proof.
  exists e_module. split; [exact module_parses|]. split.
  - repeat split.
    + constructor; [now left|]. constructor; [|constructor].
      right. split; [reflexivity|]. now exists 0%N.
    + exists 0%N, codec_function. repeat split. now left.
  - intros hfc memory runtime. split.
    + exists witness, e_inst, 3%N, 0%N.
      apply witness_linked with (i := 1%N); [now left|reflexivity].
    + intros s inst a ma Linked hs caller p l q n r k.
      pose proof Linked as (_ & _ & _ & _ & i & Export & _).
      assert (Hi : i = 1%N).
      { destruct Export as [E|[E|[]]];
          [injection E; intros; subst; reflexivity|vm_compute in E; discriminate]. }
      subst i.
      destruct (linked_closure "e_codec" s inst a ma 1%N Linked Export)
        as (ty & fn & Fn & Ty & _ & Code & Mi' & m & Ms & Ml).
      cbn in Fn. injection Fn as <-. cbn in Ty. injection Ty as <-.
      exact (codec_run hs s caller a inst ma m p l q n r k Code Mi' Ms Ml).
Qed.

Theorem add_accepted : FieldEContract.add e_bytes k_bytes.
Proof.
  split; [exact FieldK.add_accepted|].
  exists e_module, FieldK.k_module.
  split; [exact module_parses|]. split; [exact FieldK.module_parses|]. split.
  { repeat split.
    - constructor; [now left|]. constructor; [|constructor].
      right. split; [reflexivity|]. now exists 0%N.
    - exists 1%N, add_function. repeat split. right; now left. }
  split.
  { exists 0%N. split; [right; now left|reflexivity]. }
  intros hfc memory runtime. split.
  - exists witness, e_inst, 4%N, 0%N. split.
    + apply witness_linked with (i := 2%N); [right; now left|reflexivity].
    + exists k_inst, 0%N. split.
      * split; [reflexivity|]. split.
        -- constructor; [exists FieldKContract.signature; now split|].
           constructor; [exists FieldKContract.signature; now split|].
           constructor; [exists FieldKContract.square_signature; now split|constructor].
        -- exists 0%N. split; [now left|reflexivity].
      * cbn. constructor; [|constructor]. split.
        -- exists 0%N. split; [now left|reflexivity].
        -- intros _. reflexivity.
  - intros s inst a ma (Linked & _) hs caller p pl q ql o n r k.
    pose proof Linked as (_ & _ & _ & _ & i & Export & _).
    assert (Hi : i = 2%N).
    { destruct Export as [E|[E|[]]];
        [vm_compute in E; discriminate|injection E; intros; subst; reflexivity]. }
    subst i.
    destruct (linked_closure "e_add" s inst a ma 2%N Linked Export)
      as (ty & fn & Fn & Ty & _ & Code & Mi' & m & Ms & Ml).
    cbn in Fn. injection Fn as <-. cbn in Ty. injection Ty as <-.
    exact (add_run hs s caller a inst ma m p pl q ql o n r k Code Mi' Ms Ml).
Qed.
