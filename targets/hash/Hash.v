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

(* Reuse the codec's guard compiler and memory lemmas. Only the two
   lengths change. Validate the complete regions before capacity. *)
Definition hash_valid :=
  let p := Get 0%N in let m := Get 1%N in
  let q := Get 2%N in let n := Get 3%N in
  let r := Get 4%N in let k := Get 5%N in
  let v := Bin Eq m (Lit 32) in
  let v := Bin Band v (fits p m) in
  let v := Bin Band v (fits q n) in
  let v := Bin Band v (fits r k) in
  let v := Bin Band v (apart p m q n) in
  let v := Bin Band v (apart p m r k) in
  Bin Band v (apart q n r k).
Definition hash_short := Bin Lt (Get 3%N) (Lit 48).
Lemma hash_valid_ok p m q n r k :
  decides (eval [p;m;q;n;r;k] hash_valid) (regions p m q n r k).
Proof.
  set (args := [p;m;q;n;r;k]).
  pose proof (both _ _ _ _ (both _ _ _ _ (both _ _ _ _
    (both _ _ _ _ (both _ _ _ _ (both _ _ _ _ (equal m (I32.repr 32))
      (fits_ok args (Get 0%N) (Get 1%N))) (fits_ok args (Get 2%N) (Get 3%N)))
      (fits_ok args (Get 4%N) (Get 5%N)))
      (apart_ok args (Get 0%N) (Get 1%N) (Get 2%N) (Get 3%N)))
      (apart_ok args (Get 0%N) (Get 1%N) (Get 4%N) (Get 5%N)))
      (apart_ok args (Get 2%N) (Get 3%N) (Get 4%N) (Get 5%N))) as H.
  change (I32.unsigned (I32.repr 32)) with 32%Z in H.
  unfold decides, regions. unfold decides in H.
  destruct H as [[E T]|[E T]]; [left|right]; split; try exact E;
    unfold args in T; cbn [eval nth N.to_nat Pos.to_nat] in T; tauto.
Qed.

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
  Build_module_func 0%N [] (guard (-2) (zero hash_valid) ++ guard (-1) hash_short ++ halves_body).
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
    (args := [word p;word l;word q;word n;word r;word k]) (defaults := []);
    [exact Ha|reflexivity|reflexivity|].
  apply (guard_run _ hs s caller _ [p;l;q;n;r;k] (-2) (zero hash_valid) _
     (~ regions p l q n r k) (regions p l q n r k)).
  - reflexivity.
  - vm_compute. repeat split; lia.
  - change ((calc Eq (eval [p;l;q;n;r;k] hash_valid) I32.zero = I32.one /\ ~ regions p l q n r k) \/
           (calc Eq (eval [p;l;q;n;r;k] hash_valid) I32.zero = I32.zero /\ regions p l q n r k)).
    destruct (hash_valid_ok p l q n r k) as [[E V]|[E V]]; rewrite E; [right|left]; now split.
  - intro H. exists s,(I32.repr (-2)). split; [reflexivity|]. left. auto.
  - intro V.
    apply (guard_run _ hs s caller _ [p;l;q;n;r;k] (-1) hash_short _
      (I32.unsigned n < 48)%Z (48 <= I32.unsigned n)%Z).
    + reflexivity.
    + vm_compute. repeat split; lia.
    + destruct (less n (I32.repr 48)) as [[E H]|[E H]];
        change (I32.unsigned (I32.repr 48)) with 48%Z in H;
        [left|right]; split; try exact E; lia.
    + intro H. exists s,(I32.repr (-1)). split; [reflexivity|]. right; left. auto.
    + intro H. apply (halves_body_run _ hs s caller _ p q ma m);
        [reflexivity|reflexivity|exact Mi|exact Ms| | |].
      * destruct V as (L & [_ P] & _). unfold offset. rewrite Ml. lia.
      * destruct V as (_ & _ & [_ Q] & _). unfold offset. rewrite Ml. lia.
      * intros t W. exists t,(I32.repr 48). split; [reflexivity|].
        right; right. auto.
Qed.
End Run.

Theorem halves_accepted : HashContract.halves hash_bytes e_bytes.
Proof.
  split; [exact codec_accepted|].
  exists hash_module, codec_module. split; [exact hash_parses|].
  split; [exact module_parses|]. split.
  - repeat split.
    + constructor; [now left|]. constructor; [|constructor].
      right. exists 0%N. split; [reflexivity|now left].
    + exists 0%N. now right; left.
    + exists 0%N, halves_function. repeat split. now left.
  - intros hfc memory runtime. split.
    (* Both instances share memory 0. Function 0 is the codec export
       and the only imported function. Function 1 is hash_halves. *)
    + pose (ei := Build_moduleinst [signature] [0%N] [] [0%N] [] [] [] []).
      pose (hi := Build_moduleinst [signature] [0%N;1%N] [] [0%N] [] [] [] []).
      pose (m := Build_meminst limits4G (mem_make (2^32)%N)).
      exists (Build_store_record [FC_func_native signature ei codec_function;
        FC_func_native signature hi halves_function] [] [m] [] [] []), hi, 1%N, 0%N.
      split.
      * split; [reflexivity|]. split.
        -- exists [0%N], [1%N]. split; [reflexivity|]. split.
           ++ constructor; [|constructor]. exists (FC_func_native signature ei codec_function).
              now split.
           ++ constructor; [exists signature; now split|constructor].
        -- split; [reflexivity|]. split.
           ++ exists m. split; [reflexivity|]. split; [reflexivity|].
              exact (mem_make_length (2^32)%N).
           ++ exists 1%N. split; [now left|reflexivity].
      * exists ei, 0%N. split.
        -- split; [reflexivity|]. split.
           ++ exists [], [0%N]. split; [reflexivity|]. split; [constructor|].
              constructor; [exists signature; now split|constructor].
           ++ split; [reflexivity|]. split.
              ** exists m. split; [reflexivity|]. split; [reflexivity|].
                 exact (mem_make_length (2^32)%N).
              ** exists 0%N. split; [now left|reflexivity].
        -- constructor; [reflexivity|constructor].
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
