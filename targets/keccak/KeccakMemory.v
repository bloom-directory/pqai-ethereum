(* Slice and store lemmas adapted from field-e/FieldEMemory.v. *)
From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem.
From PQAI Require Import Steps Determinacy Termination.
From Specs Require Import KeccakContract.
Import ListNotations.
Local Open Scope list_scope.

From PQAI Require Import KeccakSteps.
(* A contiguous byte slice in an arbitrary WasmCert memory. *)
Section Slices.
Context {memory : BlockUpdateMemory}.

Definition slice (m : meminst) (p : N) (bs : bytes) :=
  forall i, i < List.length bs ->
    mem_lookup (p + N.of_nat i)%N (meminst_data m) = nth_error bs i.

Lemma slice_aux m p bs start :
  slice m (p + N.of_nat start)%N bs ->
  those0 (List.map (fun i => mem_lookup (p + N.of_nat i)%N (meminst_data m))
    (seq.iota start (List.length bs))) = Some bs.
Proof.
  revert start. induction bs as [|b bs IH]; intros start H; [reflexivity|].
  cbn [List.length seq.iota List.map].
  pose proof (H 0 (Nat.lt_0_succ _)) as E.
  rewrite N.add_0_r in E. rewrite E. cbn [nth_error those0].
  rewrite IH; [reflexivity|]. intros i Hi.
  specialize (H (S i) (proj1 (Nat.succ_lt_mono _ _) Hi)).
  replace (p + N.of_nat (S start) + N.of_nat i)%N with
    (p + N.of_nat start + N.of_nat (S i))%N by lia. exact H.
Qed.

Lemma slice_read m p bs n :
  List.length bs = n -> slice m p bs -> read_bytes m p n = Some bs.
Proof.
  intros <- H. unfold read_bytes. rewrite <- those_those0.
  apply slice_aux. now rewrite N.add_0_r.
Qed.

Lemma slice_app m p bs cs :
  slice m p bs -> slice m (p + N.of_nat (List.length bs))%N cs -> slice m p (bs ++ cs).
Proof.
  intros B C i Hi. rewrite length_app in Hi.
  destruct (lt_dec i (List.length bs)).
  - rewrite nth_error_app1 by assumption. now apply B.
  - rewrite nth_error_app2 by lia.
    replace (p + N.of_nat i)%N with
      (p + N.of_nat (List.length bs) + N.of_nat (i - List.length bs))%N by lia.
    apply C. lia.
Qed.

Lemma slice_exists m p n :
  (p + N.of_nat n <= mem_length m)%N ->
  exists bs, List.length bs = n /\ slice m p bs.
Proof.
  revert p. induction n as [|n IH]; intros p H.
  - exists []. split; [reflexivity|]. intros i Hi. inversion Hi.
  - destruct (IH (p+1)%N ltac:(lia)) as (bs & L & B).
    destruct (mem_lookup p (meminst_data m)) as [b|] eqn:E.
    + exists (b::bs). split; [cbn; lia|].
      intros [|i] Hi; cbn [List.length] in Hi.
      * now rewrite N.add_0_r.
      * replace (p + N.of_nat (S i))%N with (p + 1 + N.of_nat i)%N by lia.
        apply B. lia.
    + exfalso. apply (mem_lookup_ib (mem := meminst_data m) (i := p)); [unfold mem_length in H; lia|exact E].
Qed.
End Slices.
Definition limb_value bs := I64.repr (join bs).
Definition limb_bytes x := split 8 (I64.unsigned x).

Lemma loaded bs : wasm_deserialise bs T_i64 = VAL_int64 (limb_value bs).
Proof.
  assert (Memdata.int_of_bytes bs = join bs).
  { induction bs; [reflexivity|]. cbn [Memdata.int_of_bytes join].
    rewrite IHbs, Z.mul_comm. reflexivity. }
  change (VAL_int64 (I64.repr (Memdata.int_of_bytes bs)) = VAL_int64 (limb_value bs)).
  now rewrite H.
Qed.

Lemma set_at {A : Type} (xs : list A) i x y :
  nth_error xs i = Some x ->
  let ys := seq.set_nth y xs i y in
  List.length ys = List.length xs /\ nth_error ys i = Some y /\
  forall j, j <> i -> nth_error ys j = nth_error xs j.
Proof.
  revert i. induction xs as [|a xs IH]; intros [|i] E; try discriminate.
  - repeat split. intros [|j] H; [contradiction|reflexivity].
  - destruct (IH i E) as (L & V & T). cbn [seq.set_nth List.length nth_error].
    split; [now rewrite L|]. split; [exact V|].
    intros [|j] H; [reflexivity|]. apply T. lia.
Qed.
Section Writes.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}.

Definition untouched (ma : memaddr) (s t : store_record) :=
  s_funcs t = s_funcs s /\ s_tables t = s_tables s /\ s_globals t = s_globals s /\
  s_elems t = s_elems s /\ s_datas t = s_datas s /\
  List.length (s_mems t) = List.length (s_mems s) /\
  forall other, other <> ma -> lookup_N (s_mems t) other = lookup_N (s_mems s) other.

Lemma untouched_trans ma s t v :
  untouched ma s t -> untouched ma t v -> untouched ma s v.
Proof.
  intros (A & B & C & D & E & F & G) (A' & B' & C' & D' & E' & F' & G').
  repeat split; try congruence. intros j Hj. now rewrite G', G by assumption.
Qed.

Definition outside (m m' : meminst) (p : N) :=
  forall i, (i < p \/ p + 8 <= i)%N ->
    mem_lookup i (meminst_data m') = mem_lookup i (meminst_data m).

Lemma store_word s inst ma m p off x :
  inst_mems inst = [ma] -> lookup_N (s_mems s) ma = Some m ->
  (p + off + 8 <= mem_length m)%N ->
  exists t m', smem_store s inst p off (VAL_int64 x) T_i64 = Some t /\
    untouched ma s t /\ lookup_N (s_mems t) ma = Some m' /\
    meminst_type m' = meminst_type m /\ mem_length m' = mem_length m /\
    slice m' (p+off)%N (limb_bytes x) /\ outside m m' (p+off)%N.
Proof.
  intros Mi Ms Bound.
  pose (gen := fun n => match lookup_N (limb_bytes x) n with
    | Some b => b | None => #00 end).
  destruct (mem_update_gen (p+off)%N 8%N gen (meminst_data m)) as [d|] eqn:U.
  2: { exfalso. exact (@mem_update_gen_ib memory _ _ gen _ Bound U). }
  pose (m' := Build_meminst (meminst_type m) d).
  exists (upd_s_mem s (seq.set_nth m' (s_mems s) (N.to_nat ma) m')), m'.
  destruct (set_at _ _ _ m' Ms) as (L & Hm & Ho).
  split.
  - unfold smem_store. rewrite Mi. change (lookup_N [ma] 0%N) with (Some ma).
    cbn beta iota. rewrite Ms. unfold store.
    change (N.of_nat (ssrnat.nat_of_bin (tnum_length T_i64))) with 8%N.
    rewrite (proj2 (N.leb_le _ _) Bound).
    unfold write_bytes_meminst, write_bytes, write_bytes_gen.
    change (bytes_takefill _ _ _) with (limb_bytes x).
    change (N.of_nat (List.length (limb_bytes x))) with 8%N.
    change (mem_update_gen _ _ _ _) with (mem_update_gen (p+off)%N 8%N gen (meminst_data m)). rewrite U. reflexivity.
  - split.
    + unfold untouched. cbn [upd_s_mem s_funcs s_tables s_globals s_elems s_datas s_mems].
      repeat split; try assumption. intros j Hj. apply Ho. lia.
    + split; [exact Hm|]. split; [reflexivity|]. split.
      * symmetry. exact (@mem_update_gen_length memory _ _ _ _ _ U).
      * split.
        -- intros i Hi. change (List.length (limb_bytes x)) with 8 in Hi.
           transitivity (Some (gen (N.of_nat i))).
           { exact (@mem_update_gen_lookup memory _ _ _ _ _ (N.of_nat i) U ltac:(lia)). }
           unfold gen, lookup_N. rewrite Nat2N.id.
           destruct (nth_error (limb_bytes x) i) eqn:E; [symmetry; exact E|].
           apply nth_error_None in E. change (List.length (limb_bytes x)) with 8 in E. lia.
        -- intros i [H|H].
           ++ exact (@mem_update_gen_lookup_lt memory _ _ _ _ _ i U H).
           ++ exact (@mem_update_gen_lookup_ge memory _ _ _ _ _ i U ltac:(lia)).
Qed.
End Writes.
