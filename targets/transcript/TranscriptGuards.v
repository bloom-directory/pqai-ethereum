From Stdlib Require Import List NArith ZArith Lia Bool.
From Wasm Require Import bytes datatypes operations opsem.
From Specs Require FieldEContract TranscriptContract.
From PQAI Require Import TranscriptCode.
Import ListNotations.
Local Open Scope list_scope.
Module F := FieldEContract.
Module T := TranscriptContract.

(* The checks that run before the first write. Adapted from
   field-e/FieldEGuards.v: more regions, and a plan length divisible by
   four instead of an input length of 24. *)
Definition zero e := Bin Eq e (Lit 0).
Definition fits p n :=
  Bin And (zero (Bin And p (Lit 7))) (Bin Or (zero n) (Bin Le p (Bin Sub (Lit 0) n))).
Definition before p n q := Bin And (Bin Le p q) (Bin Le n (Bin Sub q p)).
Definition apart p m q n :=
  Bin Or (Bin Or (Bin Or (zero m) (zero n)) (before p m q)) (before q n p).
Definition valid :=
  let p := Get 0 in let l := Get 1 in let cmds := Get 2 in let len := Get 3 in
  let out := Get 4 in let n := Get 5 in let r := Get 6 in let k := Get 7 in
  let v := zero (Bin And len (Lit 3)) in
  let v := Bin And v (fits p l) in
  let v := Bin And v (fits cmds len) in
  let v := Bin And v (fits out n) in
  let v := Bin And v (fits r k) in
  let v := Bin And v (apart p l cmds len) in
  let v := Bin And v (apart p l out n) in
  let v := Bin And v (apart p l r k) in
  let v := Bin And v (apart cmds len out n) in
  let v := Bin And v (apart cmds len r k) in
  Bin And v (apart out n r k).
(* The response is one byte longer than the tokens. *)
Definition room := Bin And (Bin Lt (Get 1) (Get 5)) (Bin Lt (Get 1) (Lit 0x7fffffff)).

(* A computed flag is one exactly when the proposition holds. *)
Definition decides v (P : Prop) := (v = F.I32.one /\ P) \/ (v = F.I32.zero /\ ~ P).
Lemma both a b P Q : decides a P -> decides b Q -> decides (calc And a b) (P /\ Q).
Proof.
  intros [[-> ?] | [-> ?]] [[-> ?] | [-> ?]]; [left|right|right|right]; split; try reflexivity; tauto.
Qed.
Lemma either a b P Q : decides a P -> decides b Q -> decides (calc Or a b) (P \/ Q).
Proof.
  intros [[-> ?] | [-> ?]] [[-> ?] | [-> ?]]; [left|left|left|right]; split; try reflexivity; tauto.
Qed.
Lemma decided v P Q : decides v P -> (P <-> Q) -> decides v Q.
Proof. unfold decides. tauto. Qed.

Local Open Scope Z_scope.
Local Abbreviation u := F.I32.unsigned.

Lemma equal a b : decides (calc Eq a b) (u a = u b).
Proof.
  cbn [calc]. unfold F.I32.eq.
  destruct (Coqlib.zeq (u a) (u b)); [left|right]; split; try reflexivity; assumption.
Qed.
Lemma unequal a b : decides (calc Ne a b) (u a <> u b).
Proof.
  cbn [calc]. unfold F.I32.eq.
  destruct (Coqlib.zeq (u a) (u b)); [right|left]; split; try reflexivity; tauto.
Qed.
Lemma leq a b : decides (calc Le a b) (u a <= u b).
Proof.
  cbn [calc]. unfold F.I32.ltu.
  destruct (Coqlib.zlt (u b) (u a)); [right|left]; split; try reflexivity; lia.
Qed.
Lemma less a b : decides (calc Lt a b) (u a < u b).
Proof.
  cbn [calc]. unfold F.I32.ltu.
  destruct (Coqlib.zlt (u a) (u b)); [left|right]; split; try reflexivity; lia.
Qed.

(* Masking with 2^k - 1 is the remainder modulo 2^k. *)
Lemma masked p k : 0 <= k < 32 -> u (F.I32.and p (F.I32.repr (Z.ones k))) = u p mod 2^k.
Proof.
  intro K. assert (B : 0 < 2^k <= 2^31).
  { split; [apply Z.pow_pos_nonneg; lia|]. apply Z.pow_le_mono_r; lia. }
  unfold F.I32.and. rewrite (u_repr (Z.ones k)) by (rewrite Z.ones_equiv; lia).
  rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (u p) (2^k) ltac:(lia)).
  apply u_repr. lia.
Qed.

Lemma neg_length n : u n <> 0 -> u (F.I32.sub F.I32.zero n) = 2^32 - u n.
Proof.
  intro H. unfold F.I32.sub. rewrite F.I32.unsigned_repr_eq.
  change (u F.I32.zero) with 0. change F.I32.modulus with (2^32).
  pose proof (u_range n). symmetry. apply Z.mod_unique with (q := -1); lia.
Qed.

Lemma difference p q : u p <= u q -> u (F.I32.sub q p) = u q - u p.
Proof. intro H. pose proof (u_range p). pose proof (u_range q). apply u_repr. lia. Qed.

Lemma fits_ok r p n : decides (eval r (fits p n)) (F.in_bounds (eval r p) (eval r n)).
Proof.
  unfold fits, zero, F.in_bounds. cbn [eval]. apply both.
  - change (calc And) with F.I32.and. change 8 with (2^3). rewrite <- (masked _ 3) by lia. apply equal.
  - change (F.I32.repr 0) with F.I32.zero. change (calc Sub) with F.I32.sub.
    pose proof (either _ _ _ _ (equal (eval r n) F.I32.zero)
      (leq (eval r p) (F.I32.sub F.I32.zero (eval r n)))) as H.
    change (u F.I32.zero) with 0 in H. pose proof (u_range (eval r p)).
    apply (decided _ _ _ H). destruct (Z.eq_dec (u (eval r n)) 0) as [E | E]; [lia|].
    rewrite neg_length by exact E. lia.
Qed.

Lemma before_ok r p n q :
  decides (eval r (before p n q)) (u (eval r p) + u (eval r n) <= u (eval r q)).
Proof.
  unfold before. cbn [eval].
  pose proof (both _ _ _ _ (leq (eval r p) (eval r q))
    (leq (eval r n) (F.I32.sub (eval r q) (eval r p)))) as H.
  change (calc Sub) with F.I32.sub. pose proof (u_range (eval r n)).
  apply (decided _ _ _ H). destruct (Z_le_dec (u (eval r p)) (u (eval r q))) as [E | E]; [|lia].
  rewrite difference by exact E. lia.
Qed.

Lemma apart_ok r p m q n :
  decides (eval r (apart p m q n)) (F.disjoint (eval r p) (eval r m) (eval r q) (eval r n)).
Proof.
  pose proof (either _ _ _ _ (either _ _ _ _ (either _ _ _ _
    (equal (eval r m) F.I32.zero) (equal (eval r n) F.I32.zero))
    (before_ok r p m q)) (before_ok r q n p)) as H.
  apply (decided _ _ _ H). change (u F.I32.zero) with 0. unfold F.disjoint. tauto.
Qed.

(* The first eight locals are the arguments. *)
Lemma valid_ok p l cmds len out n r k more :
  decides (eval (p :: l :: cmds :: len :: out :: n :: r :: k :: more) valid)
    (T.regions p l cmds len out n r k).
Proof.
  set (e := p :: l :: cmds :: len :: out :: n :: r :: k :: more).
  pose proof (equal (F.I32.and len (F.I32.repr (Z.ones 2))) F.I32.zero) as Four.
  rewrite masked in Four by lia.
  pose proof (both _ _ _ _ (both _ _ _ _ (both _ _ _ _ (both _ _ _ _ (both _ _ _ _
    (both _ _ _ _ (both _ _ _ _ (both _ _ _ _ (both _ _ _ _ (both _ _ _ _ Four
      (fits_ok e (Get 0) (Get 1))) (fits_ok e (Get 2) (Get 3)))
      (fits_ok e (Get 4) (Get 5))) (fits_ok e (Get 6) (Get 7)))
      (apart_ok e (Get 0) (Get 1) (Get 2) (Get 3)))
      (apart_ok e (Get 0) (Get 1) (Get 4) (Get 5)))
      (apart_ok e (Get 0) (Get 1) (Get 6) (Get 7)))
      (apart_ok e (Get 2) (Get 3) (Get 4) (Get 5)))
      (apart_ok e (Get 2) (Get 3) (Get 6) (Get 7)))
      (apart_ok e (Get 4) (Get 5) (Get 6) (Get 7))) as H.
  apply (decided _ _ _ H). unfold e. cbn [eval nth]. change (u F.I32.zero) with 0.
  change (2^2) with 4. unfold T.regions. tauto.
Qed.

(* Neither side of this comparison can wrap, even for 2^32 - 1 token bytes. *)
Lemma room_ok p l cmds len out n more :
  decides (eval (p :: l :: cmds :: len :: out :: n :: more) room)
    (u l + 1 <= u n /\ u l + 1 < 2^31).
Proof.
  pose proof (both _ _ _ _ (less l n) (less l (F.I32.repr 0x7fffffff))) as H.
  apply (decided _ _ _ H). change (u (F.I32.repr 0x7fffffff)) with (2^31 - 1). lia.
Qed.
Local Close Scope Z_scope.
