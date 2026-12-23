From Stdlib Require Import List NArith ZArith Lia Bool.
From mathcomp Require ssrnat.
From Wasm Require Import bytes datatypes operations opsem.
From Specs Require FieldEContract.
From PQAI Require Import FieldEMemory.
Import ListNotations.
Local Open Scope list_scope.
Module F := FieldEContract.

(* Byte-level effects on one memory. slice, slice_read and slice_app come
   from field-e/FieldEMemory.v. store_byte and word_value are adapted from
   store_word and loaded in that file. *)
Section Stored.
Context {memory : BlockUpdateMemory}.
Local Open Scope N_scope.

(* after is before with the bytes bs written at p. *)
Definition stored (before : meminst) (p : N) (bs : bytes) (after : meminst) :=
  meminst_type after = meminst_type before /\ mem_length after = mem_length before /\
  slice after p bs /\
  forall i, i < p \/ p + N.of_nat (List.length bs) <= i ->
    mem_lookup i (meminst_data after) = mem_lookup i (meminst_data before).

Lemma slice_nil m p : slice m p [].
Proof. intros i H. inversion H. Qed.

Lemma slice_split m p bs cs : slice m p (bs ++ cs) ->
  slice m p bs /\ slice m (p + N.of_nat (List.length bs)) cs.
Proof.
  intro H. split; intros i Hi.
  - rewrite H by (rewrite length_app; lia). now apply nth_error_app1.
  - rewrite <- N.add_assoc, <- Nat2N.inj_add, H by (rewrite length_app; lia).
    rewrite nth_error_app2 by lia. f_equal. lia.
Qed.

Lemma slice_bound m p bs : slice m p bs -> bs <> [] ->
  p + N.of_nat (List.length bs) <= mem_length m.
Proof.
  intros H N. destruct bs as [| b bs _] using rev_ind; [contradiction|]. clear N.
  specialize (H (List.length bs)). rewrite length_app in *. cbn [List.length] in *.
  rewrite nth_error_app2, Nat.sub_diag in H by lia.
  specialize (H ltac:(lia)). apply mem_lookup_some_length' in H.
  change (operations.mem_length m) with (memory.mem_length (meminst_data m)) in *.
  unfold operations.mem_length. lia.
Qed.

Lemma stored_nothing m p : stored m p [] m.
Proof. repeat split. apply slice_nil. Qed.

Lemma stored_nil m p q m' : stored m p [] m' -> stored m q [] m'.
Proof.
  intros (T & L & _ & O). split; [exact T|]. split; [exact L|]. split; [apply slice_nil|].
  intros i _. apply O. cbn. lia.
Qed.

(* A slice away from the written bytes is unchanged. *)
Lemma stored_slice m p bs m' q cs : stored m p bs m' -> slice m q cs ->
  (q + N.of_nat (List.length cs) <= p \/ p + N.of_nat (List.length bs) <= q) -> slice m' q cs.
Proof.
  intros (_ & _ & _ & O) H D i Hi. rewrite O by lia. now apply H.
Qed.

Lemma stored_app m p bs cs m1 m2 :
  stored m p bs m1 -> stored m1 (p + N.of_nat (List.length bs)) cs m2 -> stored m p (bs ++ cs) m2.
Proof.
  intros H1 H2. pose proof H1 as (T1 & L1 & S1 & O1). pose proof H2 as (T2 & L2 & S2 & O2).
  split; [congruence|]. split; [congruence|]. split.
  - apply slice_app; [|exact S2]. eapply stored_slice; [exact H2|exact S1|]. lia.
  - intros i Hi. rewrite length_app in Hi. rewrite O2, O1 by lia. reflexivity.
Qed.

Lemma stored_app_back m p bs cs m1 m2 :
  stored m (p + N.of_nat (List.length bs)) cs m1 -> stored m1 p bs m2 -> stored m p (bs ++ cs) m2.
Proof.
  intros H1 H2. pose proof H1 as (T1 & L1 & S1 & O1). pose proof H2 as (T2 & L2 & S2 & O2).
  split; [congruence|]. split; [congruence|]. split.
  - apply slice_app; [exact S2|]. eapply stored_slice; [exact H2|exact S1|]. lia.
  - intros i Hi. rewrite length_app in Hi. rewrite O2, O1 by lia. reflexivity.
Qed.

Lemma store_byte m p (x : i32) : p < mem_length m ->
  exists m', store_packed m p 0 (serialise_num (VAL_int32 x))
      (ssrnat.nat_of_bin (tp_length Tp_i8)) = Some m' /\
    stored m p [F.B8.repr (F.I32.unsigned x)] m'.
Proof.
  intro H. set (b := F.B8.repr (F.I32.unsigned x)).
  assert (E : store_packed m p 0 (serialise_num (VAL_int32 x))
      (ssrnat.nat_of_bin (tp_length Tp_i8)) =
    if N.leb (p + 0 + 1) (mem_length m) then write_bytes_meminst m (p + 0) [b] else None) by reflexivity.
  rewrite E, (proj2 (N.leb_le _ _)), N.add_0_r by lia. clear E.
  pose (gen := fun n => match lookup_N [b] n with Some b => b | None => #00 end).
  destruct (mem_update_gen p 1 gen (meminst_data m)) as [d|] eqn:U.
  2: { exfalso. assert (B : p + 1 <= mem_length m) by lia. exact (mem_update_gen_ib B U). }
  exists (Build_meminst (meminst_type m) d). split.
  - unfold write_bytes_meminst, write_bytes, write_bytes_gen.
    change (mem_update_gen _ _ _ _) with (mem_update_gen p 1 gen (meminst_data m)). now rewrite U.
  - split; [reflexivity|]. split; [symmetry; exact (mem_update_gen_length U)|]. split.
    + intros [| i] Hi; cbn in Hi; [|lia].
      exact (mem_update_gen_lookup (i := 0) U ltac:(lia)).
    + intros i [Hi | Hi]; [exact (mem_update_gen_lookup_lt U Hi)|].
      exact (mem_update_gen_lookup_ge U (N.le_ge _ _ Hi)).
Qed.

Lemma load_word m p bs : slice m p bs -> List.length bs = 4%nat ->
  load m p 0 (tnum_length T_i32) = Some bs.
Proof.
  intros H L. pose proof (slice_bound _ _ _ H ltac:(destruct bs; discriminate)) as B.
  rewrite L in B. unfold load. change (tnum_length T_i32) with 4.
  rewrite (proj2 (N.leb_le _ _)) by lia. rewrite N.add_0_r. exact (slice_read _ _ _ _ L H).
Qed.

Lemma word_value bs : wasm_deserialise bs T_i32 = VAL_int32 (F.I32.repr (F.join bs)).
Proof.
  assert (E : Memdata.int_of_bytes bs = F.join bs).
  { induction bs as [| b bs IH]; [reflexivity|]. cbn [Memdata.int_of_bytes F.join].
    rewrite IH, Z.mul_comm. reflexivity. }
  change (VAL_int32 (F.I32.repr (Memdata.int_of_bytes bs)) = VAL_int32 (F.I32.repr (F.join bs))).
  now rewrite E.
Qed.

(* memory.copy reads a byte as an i32 and stores its low byte. *)
Lemma load_byte m p b : slice m p [b] ->
  exists bs, load_packed SX_U m p 0 (tp_length Tp_i8) (tnum_length T_i32) = Some bs /\
    exists x, wasm_deserialise bs T_i32 = VAL_int32 x /\ F.B8.repr (F.I32.unsigned x) = b.
Proof.
  intro H. pose proof (slice_bound _ _ _ H ltac:(discriminate)) as B. cbn in B.
  exists [b; #00; #00; #00]. split.
  - assert (R : load m p 0 (tp_length Tp_i8) = Some [b]).
    { unfold load. change (tp_length Tp_i8) with 1.
      rewrite (proj2 (N.leb_le _ _)) by lia. rewrite N.add_0_r. exact (slice_read m p [b] 1 eq_refl H). }
    unfold load_packed. now rewrite R.
  - eexists. split; [apply word_value|]. cbn [F.join].
    pose proof (F.B8.unsigned_range b) as R. change F.B8.modulus with 256%Z in R.
    rewrite F.I32.unsigned_repr.
    + change (F.B8.unsigned #00) with 0%Z. rewrite !Z.mul_0_r, !Z.add_0_r. apply F.B8.repr_unsigned.
    + change (F.B8.unsigned #00) with 0%Z. change F.I32.max_unsigned with (2^32-1)%Z. lia.
Qed.
End Stored.
