From Stdlib Require Import List NArith ZArith Lia Bool.
From Wasm Require Import bytes datatypes operations opsem.
From Specs Require FieldEContract TranscriptContract.
Import ListNotations.
Local Open Scope list_scope.
Module F := FieldEContract.
Module T := TranscriptContract.
Local Open Scope Z_scope.

(* The contract's walk, split into the two passes of the module: verdict
   uses lengths alone, payload the bytes. *)
Definition width n := if Z.eqb n T.scalar then 24 else n.
Fixpoint verdict (plan : list F.B8.int) (left : Z) : Z :=
  match plan with
  | [] => if Z.eqb left 0 then 0 else 2
  | a :: b :: c :: d :: rest =>
      let n := width (F.join [a;b;c;d]) in
      if Z.leb n left then verdict rest (left - n) else 1
  | _ => 1
  end.
Fixpoint payload (plan proof : list F.B8.int) : list F.B8.int :=
  match plan with
  | a :: b :: c :: d :: rest =>
      let n := F.join [a;b;c;d] in
      if Z.eqb n T.scalar then firstn 24 proof ++ payload rest (skipn 24 proof)
      else let cut := (List.length proof - Z.to_nat n)%nat in
        skipn cut proof ++ payload rest (firstn cut proof)
  | _ => []
  end.

Lemma join_range bs : 0 <= F.join bs < 256 ^ Z.of_nat (List.length bs).
Proof.
  induction bs as [| b bs IH]; [cbn; lia|]. cbn [F.join List.length].
  pose proof (F.B8.unsigned_range b) as R. change F.B8.modulus with 256 in R.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.

Lemma split_join bs : F.split (List.length bs) (F.join bs) = bs.
Proof.
  induction bs as [| b bs IH]; [reflexivity|]. cbn [F.join List.length F.split].
  pose proof (F.B8.unsigned_range b) as R. change F.B8.modulus with 256 in R. f_equal.
  - rewrite <- (F.B8.repr_unsigned b) at 2. apply F.B8.eqm_samerepr.
    exists (F.join bs). change F.B8.modulus with 256. ring.
  - rewrite (Z.mul_comm 256), Z.div_add, Z.div_small, Z.add_0_l by lia. exact IH.
Qed.

(* Every 24 bytes are a scalar, and encoding it gives the same bytes. The
   module may therefore copy a scalar instead of decoding it. *)
Lemma encode_decode bs x : F.decode bs = Some x -> F.encode x = bs.
Proof.
  unfold F.decode. destruct (Nat.eqb (List.length bs) 24) eqn:L; [|discriminate].
  apply Nat.eqb_eq in L. intro E. injection E as <-. unfold F.encode, F.limb. cbn [F.c0 F.c1 F.c2].
  assert (Limb : forall cs, List.length cs = 8%nat ->
    F.split 8 (F.I64.unsigned (F.I64.repr (F.join cs))) = cs).
  { intros cs C. rewrite F.I64.unsigned_repr; [rewrite <- C; apply split_join|].
    pose proof (join_range cs) as R. rewrite C in R. change F.I64.max_unsigned with (2^64 - 1).
    change (256 ^ Z.of_nat 8) with (2^64) in R. lia. }
  rewrite !Limb by (rewrite length_firstn, length_skipn; lia).
  change (8 * 0)%nat with 0%nat. change (8 * 1)%nat with 8%nat. change (8 * 2)%nat with 16%nat.
  rewrite (firstn_all2 (n := 8) (skipn 16 bs)) by (rewrite length_skipn; lia).
  replace (skipn 16 bs) with (skipn 8 (skipn 8 bs)) by (now rewrite skipn_skipn).
  now rewrite !firstn_skipn.
Qed.

Lemma decode_some proof : 24 <= Z.of_nat (List.length proof) ->
  exists x, F.decode (firstn 24 proof) = Some x /\ F.encode x = firstn 24 proof.
Proof.
  intro H. assert (L : List.length (firstn 24 proof) = 24%nat) by (rewrite length_firstn; lia).
  destruct (F.decode (firstn 24 proof)) as [x|] eqn:E.
  - exists x. split; [reflexivity|]. now apply encode_decode.
  - unfold F.decode in E. rewrite L in E. discriminate.
Qed.

Lemma decode_none proof : Z.of_nat (List.length proof) < 24 -> F.decode (firstn 24 proof) = None.
Proof.
  intro H. unfold F.decode. rewrite length_firstn, Nat.min_r by lia.
  destruct (Nat.eqb_spec (List.length proof) 24); [lia|reflexivity].
Qed.

(* Induction over whole commands. *)
Lemma commands (P : list F.B8.int -> Prop) : P [] ->
  (forall a b c d rest, P rest -> P (a :: b :: c :: d :: rest)) ->
  forall k plan, List.length plan = (4 * k)%nat -> P plan.
Proof.
  intros Nil Cons. induction k as [| k IH]; intros plan L.
  - destruct plan; [exact Nil|discriminate].
  - destruct plan as [| a [| b [| c [| d rest]]]]; cbn in L; try lia. apply Cons, IH. lia.
Qed.

Lemma word_range a b c d : 0 <= F.join [a;b;c;d] < 2^32.
Proof. exact (join_range [a;b;c;d]). Qed.
Lemma width_range z : 0 <= z < 2^32 -> 0 <= width z < 2^32.
Proof. unfold width. destruct (Z.eqb z T.scalar); lia. Qed.

Lemma walk_shape k plan : List.length plan = (4 * k)%nat -> forall proof,
  match T.walk plan proof with
  | T.Complete ts => verdict plan (Z.of_nat (List.length proof)) = 0 /\
      flat_map T.encode_token ts = payload plan proof
  | T.ProofExhausted => verdict plan (Z.of_nat (List.length proof)) = 1
  | T.ProofNotConsumed => verdict plan (Z.of_nat (List.length proof)) = 2
  end.
Proof.
  intro L. revert k plan L. refine (commands _ _ _).
  - intros [| x proof]; [split; reflexivity|]. cbn [T.walk verdict List.length].
    destruct (Z.eqb_spec (Z.of_nat (S (List.length proof))) 0); [lia|reflexivity].
  - intros a b c d rest IH proof. cbn [T.walk verdict payload]. unfold width.
    pose proof (word_range a b c d) as R. set (n := F.join [a;b;c;d]) in *.
    destruct (Z.eqb_spec n T.scalar) as [E | E].
    + destruct (Z.leb_spec 24 (Z.of_nat (List.length proof))) as [B | B].
      * destruct (decode_some proof B) as (x & -> & Enc). specialize (IH (skipn 24 proof)).
        rewrite length_skipn, Nat2Z.inj_sub in IH by lia. change (Z.of_nat 24) with 24 in IH.
        destruct (T.walk rest (skipn 24 proof)); cbn [T.record_token]; [|exact IH|exact IH].
        destruct IH as [V P]. split; [exact V|]. cbn [flat_map T.encode_token]. now rewrite Enc, P.
      * now rewrite decode_none.
    + destruct (Z.leb_spec n (Z.of_nat (List.length proof))) as [B | B]; [|reflexivity].
      set (cut := (List.length proof - Z.to_nat n)%nat). specialize (IH (firstn cut proof)).
      rewrite length_firstn, Nat.min_l in IH by lia.
      replace (Z.of_nat cut) with (Z.of_nat (List.length proof) - n) in IH by lia.
      destruct (T.walk rest (firstn cut proof)); cbn [T.record_token]; [|exact IH|exact IH].
      destruct IH as [V P]. split; [exact V|]. cbn [flat_map T.encode_token]. now rewrite P.
Qed.

(* The response is the tag alone, unless every byte was handed out. *)
Lemma response_shape k plan proof : List.length plan = (4 * k)%nat ->
  let v := verdict plan (Z.of_nat (List.length proof)) in
  (v = 0 /\ T.response plan proof = F.B8.repr v :: payload plan proof) \/
  ((v = 1 \/ v = 2) /\ T.response plan proof = [F.B8.repr v]).
Proof.
  intro L. pose proof (walk_shape k plan L proof) as H. cbv zeta. unfold T.response.
  destruct (T.walk plan proof) as [ts| |].
  - destruct H as [V P]. left. now rewrite V, P.
  - right. rewrite H. auto.
  - right. rewrite H. auto.
Qed.

Lemma payload_length k plan : List.length plan = (4 * k)%nat -> forall proof,
  verdict plan (Z.of_nat (List.length proof)) = 0 ->
  List.length (payload plan proof) = List.length proof.
Proof.
  intro L. revert k plan L. refine (commands _ _ _).
  - intros [| x proof]; [reflexivity|]. cbn [verdict List.length].
    destruct (Z.eqb_spec (Z.of_nat (S (List.length proof))) 0); [lia|discriminate].
  - intros a b c d rest IH proof. cbn [verdict payload]. unfold width.
    pose proof (word_range a b c d) as R. set (n := F.join [a;b;c;d]) in *.
    destruct (Z.eqb_spec n T.scalar) as [E | E]; rewrite length_app.
    + destruct (Z.leb_spec 24 (Z.of_nat (List.length proof))) as [B | B]; [|discriminate].
      intro V. rewrite IH; rewrite length_skipn; [rewrite length_firstn; lia|].
      rewrite Nat2Z.inj_sub by lia. exact V.
    + destruct (Z.leb_spec n (Z.of_nat (List.length proof))) as [B | B]; [|discriminate].
      intro V. rewrite IH; rewrite length_firstn; [rewrite length_skipn; lia|].
      rewrite Nat.min_l by lia. rewrite <- V. f_equal. lia.
Qed.
Local Close Scope Z_scope.
