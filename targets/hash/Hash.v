From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From PQAI Require Import Steps Determinacy Termination ArtifactBytes.
From Specs Require Import FieldEContract.
Import ListNotations.
Local Open Scope list_scope.

From PQAI Require Import FieldESteps.
From PQAI Require Import FieldEGuards FieldEMemory.
From PQAI Require Import FieldE.
From Specs Require Import HashContract.

From PQAI Require Import HashSteps HashGuards.

Definition add64 := BI_binop T_i64 (Binop_i BOI_add).
Definition ule64 := BI_relop T_i64 (Relop_i (ROI_le SX_U)).
Definition const64 n := BI_const_num (VAL_int64 (I64.repr n)).
Definition const32 n := BI_const_num (VAL_int32 (I32.repr n)).
Local Abbreviation get := BI_local_get.
Local Abbreviation put := BI_local_set.

Definition cache_ends :=
  [get 0%N; extend; const64 32; add64; put 6%N;
   get 2%N; extend; get 3%N; extend; add64; put 7%N;
   get 4%N; extend; get 5%N; extend; add64; put 8%N].

Definition layout_test :=
  [const32 (-2);
   get 1%N; const32 32; instr Eq;
   get 0%N; get 2%N; instr Bor; get 4%N; instr Bor;
   const32 7; instr Band; eqz32; instr Band;
   get 6%N; const64 (2^32); ule64; instr Band;
   get 7%N; const64 (2^32); ule64; instr Band;
   get 8%N; const64 (2^32); ule64; instr Band;
   get 3%N; eqz32;
   get 6%N; get 2%N; extend; ule64; instr Bor;
   get 7%N; get 0%N; extend; ule64; instr Bor; instr Band;
   get 5%N; eqz32;
   get 6%N; get 4%N; extend; ule64; instr Bor;
   get 8%N; get 0%N; extend; ule64; instr Bor; instr Band;
   get 3%N; eqz32; get 5%N; eqz32; instr Bor;
   get 7%N; get 4%N; extend; ule64; instr Bor;
   get 8%N; get 2%N; extend; ule64; instr Bor; instr Band;
   eqz32].

Definition checks := cache_ends ++ layout_test ++
  [BI_br_if 0%N; BI_drop; const32 (-1); get 3%N; const32 48; instr Lt;
   BI_br_if 0%N; BI_drop].

Definition locals64 := [T_num T_i64; T_num T_i64; T_num T_i64].
Definition defaults64 := [long I64.zero; long I64.zero; long I64.zero].
Definition cached p l q n r k :=
  [word p; word l; word q; word n; word r; word k;
   long (stop_at p (I32.repr 32)); long (stop_at q n); long (stop_at r k)].
Definition pad := BI_const_num (VAL_int64 I64.zero).
Definition halves_body :=
  [BI_local_get 2%N; BI_local_get 0%N; read64 0%N;
   BI_local_get 2%N; BI_local_get 0%N; read64 8%N;
   BI_local_get 2%N; pad;
   BI_local_get 2%N; BI_local_get 0%N; read64 16%N;
   BI_local_get 2%N; BI_local_get 0%N; read64 24%N;
   BI_local_get 2%N; pad;
   write64 40%N; write64 32%N; write64 24%N;
   write64 16%N; write64 8%N; write64 0%N;
   BI_const_num (VAL_int32 (I32.repr 48))].

Definition halves_function :=
  Build_module_func 0%N locals64 (checks ++ halves_body).
Definition hash_module :=
  Build_module [signature] [halves_function] [] [] [] [] [] None [memory_import;codec_import 0%N]
    [Build_module_export (list_byte_of_string "hash_halves") (MED_func 1%N)].

Lemma hash_parses : run_parse_module hash_bytes = Some hash_module.
Proof. vm_compute. reflexivity. Qed.

(* Relate the four loads to the two encoded E values in the contract. *)
Lemma digest_words a b c d :
  List.length a = 8 -> List.length b = 8 -> List.length c = 8 -> List.length d = 8 ->
  result_bytes (a ++ b ++ c ++ d) =
    limb_bytes (limb_value a) ++ limb_bytes (limb_value b) ++ limb_bytes I64.zero ++
    limb_bytes (limb_value c) ++ limb_bytes (limb_value d) ++ limb_bytes I64.zero.
Proof.
  intros A B C D.
  repeat match goal with
  | H : List.length ?xs = _ |- _ => destruct xs; cbn [List.length] in H;
      [try discriminate; clear H | first [discriminate | injection H as H]]
  end. reflexivity.
Qed.

Section Transfer.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}.

(* Each descending store prepends one word without disturbing the
   already-written suffix. *)
Lemma prepend_word (m m' : meminst) p x bs :
  outside m m' p -> slice m' p (limb_bytes x) -> slice m (p+8)%N bs ->
  slice m' p (limb_bytes x ++ bs).
Proof.
  intros O W R. apply slice_app; [exact W|].
  change (N.of_nat (List.length (limb_bytes x))) with 8%N.
  intros i Hi. rewrite O by lia. now apply R.
Qed.

Lemma transfer_digest s inst ma m p q :
  inst_mems inst = [ma] -> lookup_N (s_mems s) ma = Some m ->
  (offset p + 32 <= mem_length m)%N ->
  (offset q + 48 <= mem_length m)%N ->
  exists a b c d t1 t2 t3 t4 t5 t,
    load m (offset p) 0%N 8%N = Some a /\
    load m (offset p) 8%N 8%N = Some b /\
    load m (offset p) 16%N 8%N = Some c /\
    load m (offset p) 24%N 8%N = Some d /\
    smem_store s inst (offset q) 40%N (VAL_int64 I64.zero) T_i64 = Some t1 /\
    smem_store t1 inst (offset q) 32%N (VAL_int64 (limb_value d)) T_i64 = Some t2 /\
    smem_store t2 inst (offset q) 24%N (VAL_int64 (limb_value c)) T_i64 = Some t3 /\
    smem_store t3 inst (offset q) 16%N (VAL_int64 I64.zero) T_i64 = Some t4 /\
    smem_store t4 inst (offset q) 8%N (VAL_int64 (limb_value b)) T_i64 = Some t5 /\
    smem_store t5 inst (offset q) 0%N (VAL_int64 (limb_value a)) T_i64 = Some t /\
    written ma p q s t.
Proof.
  intros Mi Ms P Q.
  destruct (read_word m (offset p) 0%N ltac:(lia)) as (a & La & Ra & A).
  destruct (read_word m (offset p) 8%N ltac:(lia)) as (b & Lb & Rb & B).
  destruct (read_word m (offset p) 16%N ltac:(lia)) as (c & Lc & Rc & C).
  destruct (read_word m (offset p) 24%N ltac:(lia)) as (d & Ld & Rd & D).
  destruct (store_word s inst ma m (offset q) 40%N I64.zero Mi Ms ltac:(lia))
    as (t1 & m1 & S1 & U1 & M1 & T1 & L1 & W1 & O1).
  destruct (store_word t1 inst ma m1 (offset q) 32%N (limb_value d) Mi M1 ltac:(lia))
    as (t2 & m2 & S2 & U2 & M2 & T2 & L2 & W2 & O2).
  destruct (store_word t2 inst ma m2 (offset q) 24%N (limb_value c) Mi M2 ltac:(lia))
    as (t3 & m3 & S3 & U3 & M3 & T3 & L3 & W3 & O3).
  destruct (store_word t3 inst ma m3 (offset q) 16%N I64.zero Mi M3 ltac:(lia))
    as (t4 & m4 & S4 & U4 & M4 & T4 & L4 & W4 & O4).
  destruct (store_word t4 inst ma m4 (offset q) 8%N (limb_value b) Mi M4 ltac:(lia))
    as (t5 & m5 & S5 & U5 & M5 & T5 & L5 & W5 & O5).
  destruct (store_word t5 inst ma m5 (offset q) 0%N (limb_value a) Mi M5 ltac:(lia))
    as (t & m6 & S6 & U6 & M6 & T6 & L6 & W6 & O6).
  exists a,b,c,d,t1,t2,t3,t4,t5,t. do 10 (split; [assumption|]).
  destruct (untouched_trans _ _ _ _
    (untouched_trans _ _ _ _ U1 (untouched_trans _ _ _ _ U2 U3))
    (untouched_trans _ _ _ _ U4 (untouched_trans _ _ _ _ U5 U6)))
    as (F & Tables & G & E & Data & Len & Other).
  unfold written. do 7 (split; [assumption|]).
  exists m,m6,(a ++ b ++ c ++ d).
  split; [exact Ms|]. split; [exact M6|]. split; [congruence|]. split; [congruence|].
  fold (offset p) (offset q). rewrite N.add_0_r in Ra,W6,O6.
  assert (Len32 : List.length (a ++ b ++ c ++ d) = 32) by
    (now rewrite !length_app, La, Lb, Lc, Ld).
  split.
  - apply slice_read; [exact Len32|].
    apply slice_app; [exact Ra|]. rewrite La. apply slice_app; [exact Rb|].
    rewrite Lb. replace (offset p + N.of_nat 8 + N.of_nat 8)%N with (offset p + 16)%N by lia.
    apply slice_app; [exact Rc|]. rewrite Lc.
    replace (offset p + 16 + N.of_nat 8)%N with (offset p + 24)%N by lia. exact Rd.
  - split; [exact Len32|]. split.
    + rewrite digest_words by assumption. apply slice_read; [reflexivity|].
      eapply prepend_word; [exact O6|exact W6|].
      eapply prepend_word; [exact O5|exact W5|].
      rewrite <- N.add_assoc.
      eapply prepend_word; [exact O4|exact W4|].
      rewrite <- N.add_assoc.
      eapply prepend_word; [exact O3|exact W3|].
      rewrite <- N.add_assoc.
      eapply prepend_word; [exact O2|exact W2|].
      rewrite <- N.add_assoc. exact W1.
    + intros i Hi. pose proof (I32.unsigned_range q).
      unfold offset in O1,O2,O3,O4,O5,O6.
      rewrite O6, O5, O4, O3, O2, O1 by lia. reflexivity.
Qed.
End Transfer.

Section Run.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Lemma halves_body_run (goal : state -> Prop) hs s caller inner p q ma m :
  lookup_N (f_locs inner) 0%N = Some (word p) ->
  lookup_N (f_locs inner) 2%N = Some (word q) ->
  inst_mems (f_inst inner) = [ma] -> lookup_N (s_mems s) ma = Some m ->
  (offset p + 32 <= mem_length m)%N ->
  (offset q + 48 <= mem_length m)%N ->
  (forall t, written ma p q s t -> goal (hs,t,caller,[i32_value (I32.repr 48)])) ->
  finishes goal (running hs s caller inner (to_e_list halves_body)).
Proof.
  intros P Q Mi Ms BP BQ Hgoal.
  destruct (transfer_digest s (f_inst inner) ma m p q Mi Ms BP BQ)
    as (a & b & c & d & t1 & t2 & t3 & t4 & t5 & t &
        A & B & C & D & S1 & S2 & S3 & S4 & S5 & S6 & W).
  assert (M : smem s (f_inst inner) = Some m) by (unfold smem; rewrite Mi; exact Ms).
  pose (v := word q). pose (z := VAL_num (VAL_int64 I64.zero)).
  apply (local_get_code _ (step _) hs s caller inner [] 2%N v); [exact Q|].
  apply (local_get_code _ (step _) hs s caller inner [v] 0%N (word p)); [exact P|].
  apply (load_code _ hs s caller inner [v] p 0%N m a); [exact M|exact A|].
  apply (local_get_code _ (step _) hs s caller inner [v;wide a] 2%N v); [exact Q|].
  apply (local_get_code _ (step _) hs s caller inner [v;wide a;v] 0%N (word p)); [exact P|].
  apply (load_code _ hs s caller inner [v;wide a;v] p 8%N m b); [exact M|exact B|].
  apply (local_get_code _ (step _) hs s caller inner [v;wide a;v;wide b] 2%N v); [exact Q|].
  pose (low := [v;wide a;v;wide b;v;z]).
  apply (local_get_code _ (step _) hs s caller inner low 2%N v); [exact Q|].
  apply (local_get_code _ (step _) hs s caller inner (low ++ [v]) 0%N (word p)); [exact P|].
  apply (load_code _ hs s caller inner (low ++ [v]) p 16%N m c); [exact M|exact C|].
  apply (local_get_code _ (step _) hs s caller inner (low ++ [v;wide c]) 2%N v); [exact Q|].
  apply (local_get_code _ (step _) hs s caller inner (low ++ [v;wide c;v]) 0%N (word p)); [exact P|].
  apply (load_code _ hs s caller inner (low ++ [v;wide c;v]) p 24%N m d); [exact M|exact D|].
  pose (pairs := low ++ [v;wide c;v;wide d]).
  apply (local_get_code _ (step _) hs s caller inner pairs 2%N v); [exact Q|].
  apply (store_code _ hs s t1 caller inner pairs q 40%N I64.zero); [exact S1|].
  apply (store_code _ hs t1 t2 caller inner (low ++ [v;wide c]) q 32%N (limb_value d)); [exact S2|].
  apply (store_code _ hs t2 t3 caller inner low q 24%N (limb_value c)); [exact S3|].
  apply (store_code _ hs t3 t4 caller inner [v;wide a;v;wide b] q 16%N I64.zero); [exact S4|].
  apply (store_code _ hs t4 t5 caller inner [v;wide a] q 8%N (limb_value b)); [exact S5|].
  apply (store_code _ hs t5 t caller inner [] q 0%N (limb_value a)); [exact S6|].
  apply (returned _ (step _) hs t caller inner (word (I32.repr 48))).
  intro Hstop. apply done; [exact (Hgoal t W)|exact Hstop].
Qed.

(* Execute the straight-line predicate using a symbolic stack, top first.
   Each step uses the all-successor lemma for the given instruction. *)
Ltac predicates hs s caller inner locals code stack :=
  lazymatch code with
  | [] => idtac
  | const32 ?n :: ?rest =>
      predicates hs s caller inner locals rest (word (I32.repr n) :: stack)
  | const64 ?n :: ?rest =>
      predicates hs s caller inner locals rest (long (I64.repr n) :: stack)
  | BI_local_get ?j :: ?rest =>
      let v := eval cbv [nth N.to_nat Pos.to_nat Pos.iter_op Nat.add] in
        (nth (N.to_nat j) locals (word I32.zero)) in
      let vs := eval cbv [rev app] in (rev stack) in
      apply (local_get_code _ (step _) hs s caller inner vs j v); [reflexivity|];
      predicates hs s caller inner locals rest (v :: stack)
  | eqz32 :: ?rest =>
      lazymatch stack with
      | word ?x :: ?st =>
        let vs := eval cbv [rev app] in (rev st) in
        apply (unary_code _ hs s caller inner vs IsZero x);
        predicates hs s caller inner locals rest (word (iszero x) :: st)
      end
  | extend :: ?rest =>
      lazymatch stack with
      | word ?x :: ?st =>
        let vs := eval cbv [rev app] in (rev st) in
        apply (unary_code _ hs s caller inner vs Widen x);
        predicates hs s caller inner locals rest (long (wasm_extend_u x) :: st)
      end
  | instr ?op :: ?rest =>
      lazymatch stack with
      | word ?y :: word ?x :: ?st =>
        let vs := eval cbv [rev app] in (rev st) in
        apply (calc_code _ hs s caller inner vs x y op);
        predicates hs s caller inner locals rest (word (calc op x y) :: st)
      end
  | ule64 :: ?rest =>
      lazymatch stack with
      | long ?y :: long ?x :: ?st =>
        let vs := eval cbv [rev app] in (rev st) in
        apply (rel64_code _ hs s caller inner vs x y (ROI_le SX_U));
        predicates hs s caller inner locals rest (word (le64 x y) :: st)
      end
  end.

Lemma test_run goal hs s caller inst p l q n r k tail :
  let inner := Build_frame (cached p l q n r k) inst in
  finishes goal (running hs s caller inner
    (i32_value (I32.repr (-2)) :: i32_value (iszero (valid_word p l q n r k)) :: tail)) ->
  finishes goal (running hs s caller inner (to_e_list layout_test ++ tail)).
Proof.
  intros inner H.
  let code := eval unfold layout_test in layout_test in
  let locals := eval unfold cached in (cached p l q n r k) in
  predicates hs s caller inner locals code (@nil value).
  exact H.
Qed.

Lemma cache_run goal hs s caller inst p l q n r k tail :
  finishes goal (running hs s caller (Build_frame (cached p l q n r k) inst) tail) ->
  finishes goal (running hs s caller (Build_frame
   ([word p;word l;word q;word n;word r;word k] ++ defaults64) inst)
   (to_e_list cache_ends ++ tail)).
Proof.
  intro H.
  pose (frame3 := fun a b c => Build_frame
    [word p;word l;word q;word n;word r;word k;long a;long b;long c] inst).
  pose (pe := stop_at p (I32.repr 32)).
  pose (qe := stop_at q n).
  pose (re := stop_at r k).
  apply (local_get_code _ (step _) hs s caller _ [] 0%N (word p)); [reflexivity|].
  apply (unary_code _ hs s caller _ [] Widen p).
  apply (binop_i64_code _ (step _) hs s caller _ [] (wasm_extend_u p) (I64.repr 32) BOI_add pe);
    [reflexivity|].
  apply (set_code _ hs s caller _ (frame3 pe I64.zero I64.zero) [] 6%N pe);
    [reflexivity|cbn;lia|reflexivity|].
  apply (local_get_code _ (step _) hs s caller _ [] 2%N (word q)); [reflexivity|].
  apply (unary_code _ hs s caller _ [] Widen q).
  apply (local_get_code _ (step _) hs s caller _ [long (wasm_extend_u q)] 3%N (word n)); [reflexivity|].
  apply (unary_code _ hs s caller _ [long (wasm_extend_u q)] Widen n).
  apply (binop_i64_code _ (step _) hs s caller _ [] (wasm_extend_u q) (wasm_extend_u n) BOI_add qe);
    [reflexivity|].
  apply (set_code _ hs s caller _ (frame3 pe qe I64.zero) [] 7%N qe);
    [reflexivity|cbn;lia|reflexivity|].
  apply (local_get_code _ (step _) hs s caller _ [] 4%N (word r)); [reflexivity|].
  apply (unary_code _ hs s caller _ [] Widen r).
  apply (local_get_code _ (step _) hs s caller _ [long (wasm_extend_u r)] 5%N (word k)); [reflexivity|].
  apply (unary_code _ hs s caller _ [long (wasm_extend_u r)] Widen k).
  apply (binop_i64_code _ (step _) hs s caller _ [] (wasm_extend_u r) (wasm_extend_u k) BOI_add re);
    [reflexivity|].
  apply (set_code _ hs s caller _ (frame3 pe qe re) [] 8%N re);
    [reflexivity|cbn;lia|reflexivity|].
  exact H.
Qed.

Lemma halves_run hs s caller a inst ma m p l q n r k :
  lookup_N (s_funcs s) a = Some (FC_func_native signature inst halves_function) ->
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
    (args := [word p;word l;word q;word n;word r;word k]) (defaults := defaults64);
    [exact Ha|reflexivity|reflexivity|].
  pose (tail := to_e_list ([BI_br_if 0%N; BI_drop; const32 (-1); get 3%N;
    const32 48; instr Lt; BI_br_if 0%N; BI_drop] ++ halves_body)).
  change (to_e_list (checks ++ halves_body)) with
    (to_e_list cache_ends ++ (to_e_list layout_test ++ tail)).
  apply (cache_run _ hs s caller inst p l q n r k).
  apply (test_run _ hs s caller inst p l q n r k).
  destruct (hash_valid_ok p l q n r k) as [[E V]|[E Bad]]; rewrite E.
  - apply (branch_code _ hs s caller _ (I32.repr (-2)) false). apply drop_code.
    apply (local_get_code _ (step _) hs s caller _ [word (I32.repr (-1))] 3%N (word n)); [reflexivity|].
    apply (calc_code _ hs s caller _ [word (I32.repr (-1))] n (I32.repr 48) Lt).
    destruct (less n (I32.repr 48)) as [[L H]|[L H]]; rewrite L;
      change (I32.unsigned (I32.repr 48)) with 48%Z in H.
    + apply (branch_code _ hs s caller _ (I32.repr (-1)) true). apply branch_result.
      exists s,(I32.repr (-1)). split; [reflexivity|]. right; left. auto.
    + apply (branch_code _ hs s caller _ (I32.repr (-1)) false). apply drop_code.
      assert (Cap : (48 <= I32.unsigned n)%Z) by lia.
      apply (halves_body_run _ hs s caller _ p q ma m);
        [reflexivity|reflexivity|exact Mi|exact Ms| | |].
      * destruct V as (L' & [_ P] & _). unfold offset. rewrite Ml. lia.
      * destruct V as (_ & _ & [_ Q] & _). unfold offset. rewrite Ml. lia.
      * intros t W. exists t,(I32.repr 48). split; [reflexivity|].
        right; right. auto.
  - apply (branch_code _ hs s caller _ (I32.repr (-2)) true). apply branch_result.
    exists s,(I32.repr (-2)). split; [reflexivity|]. left. auto.
Qed.
End Run.

(* Select the typed export promised by the interface. Its address comes
   from the instance, after the prefix of imported functions. *)
Lemma own_at {A B : Type} (R : A -> B -> Prop) xs ys i x :
  Forall2 R xs ys -> nth_error xs i = Some x ->
  exists y, nth_error ys i = Some y /\ R x y.
Proof.
  intro P. revert i. induction P; intros [|i] E; cbn in E; try discriminate.
  - injection E as <-. eexists. split; [reflexivity|assumption].
  - exact (IHP i E).
Qed.

Lemma keep_lookup {A : Type} (xs : list A) i x y :
  lookup_N xs i = Some x -> lookup_N (xs ++ [y]) i = Some x.
Proof.
  unfold lookup_N. intro H. rewrite nth_error_app1; [exact H|].
  apply nth_error_Some. congruence.
Qed.

Section Linking.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Lemma extend_codec em :
  FieldEContract.interface "e_codec" em ->
  FieldEContract.correct "e_codec" em ->
  exists s inst a ma, HashContract.linked hash_module em s inst a ma.
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & idx & fn & Export & Local & TypeOf)
    [(s & ei & old & ma & Types & (imports & own & Func & Imports & Own) &
      Mem & Bounds & _) _].
  destruct (own_at _ _ _ _ _ Own Local) as (ea & Addr & ty & Ty & Entry).
  rewrite TypeOf in Ty. injection Ty as <-.
  pose (ha := N.of_nat (List.length (s_funcs s))).
  pose (hi := Build_moduleinst [signature] [ea;ha] [] [ma] [] [] [] []).
  pose (hf := FC_func_native signature hi halves_function).
  exists (Build_store_record (s_funcs s ++ [hf]) (s_tables s) (s_mems s)
    (s_globals s) (s_elems s) (s_datas s)), hi, ha, ma.
  split.
  - split; [reflexivity|]. split.
    + exists [ea], [ha]. split; [reflexivity|]. split.
      * constructor; [|constructor]. eexists. split; [apply keep_lookup; exact Entry|reflexivity].
      * constructor; [|constructor]. exists signature. split; [reflexivity|].
        unfold lookup_N, ha. cbn [s_funcs].
        rewrite Nat2N.id, nth_error_app2, Nat.sub_diag; [reflexivity|lia].
    + split; [reflexivity|]. split; [exact Bounds|].
      exists 1%N. split; [now left|reflexivity].
  - exists ei, ea. split; [|constructor; [reflexivity|constructor]].
    split; [exact Types|]. split.
    + exists imports, own. split; [exact Func|]. split.
      * eapply Forall2_impl; [|exact Imports].
        intros t a (f & E & T). exists f. split; [now apply keep_lookup|exact T].
      * eapply Forall2_impl; [|exact Own].
        intros f a (t & T & E). exists t. split; [exact T|now apply keep_lookup].
    + split; [exact Mem|]. split; [exact Bounds|].
      eexists. split; [exact Export|].
      unfold lookup_N. rewrite Func, N2Nat.inj_add, Nat2N.id.
      assert (Len : List.length (function_imports em) = List.length imports)
        by exact (Forall2_length Imports).
      rewrite nth_error_app2 by lia.
      replace (List.length (function_imports em) + N.to_nat idx - List.length imports)
        with (N.to_nat idx) by lia. exact Addr.
Qed.
End Linking.

Theorem halves_accepted : HashContract.halves hash_bytes e_bytes.
Proof.
  split; [exact codec_accepted|].
  destruct codec_accepted as (em & Parse & Interface & Correct).
  exists hash_module, em. split; [exact hash_parses|].
  split; [exact Parse|]. split.
  - repeat split.
    + constructor; [now left|]. constructor; [|constructor].
      right. exists 0%N. split; [reflexivity|now left].
    + exists 0%N. now right; left.
    + exists 0%N, halves_function. repeat split. now left.
  - intros hfc memory runtime. split.
    + exact (extend_codec em Interface (Correct hfc memory runtime)).
    (* The body encodes directly, so no hypothesis about the behavior
       of the imported function is needed to execute it. *)
    + intros s inst a ma [(_ & (imports & own & Func & Imports & Own) &
        Mi & (m & Ms & _ & Ml) & i & Export & Addr) _] hs caller p l q n r k.
      destruct Export as [E|[]]. injection E as <-.
      inversion Imports as [|ty ea tys addrs Entry Rest]; subst.
      inversion Rest; subst. rewrite Func in Addr.
      inversion Own as [|fn addr rest other LocalFn Tail]; subst.
      cbn in Addr. injection Addr as ->.
      destruct LocalFn as (t & Ty & Fn). cbn in Ty. injection Ty as <-.
      exact (halves_run hs s caller a inst ma m p l q n r k Fn Mi Ms Ml).
Qed.
