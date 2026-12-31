From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem.
From PQAI Require Import Steps Determinacy Termination.
From Specs Require Import FieldEContract.
Import ListNotations.
Local Open Scope list_scope.
From PQAI Require Import FieldESteps FieldEGuards HashSteps.
From Specs Require Import HashContract.

Local Abbreviation u := I32.unsigned.
Local Abbreviation w := I64.unsigned.
Local Abbreviation widen := wasm_extend_u.
Local Open Scope Z_scope.

Definition stop_at p n := I64.add (widen p) (widen n).
Definition le64 x y := wasm_bool (negb (I64.ltu y x)).
Definition iszero := calc Eq I32.zero.
Definition aligned3 p q r :=
  iszero (I32.and (I32.or (I32.or p q) r) (I32.repr 7)).

Lemma widened x : w (widen x) = u x.
Proof.
  change (w (I64.repr (u x)) = u x).
  apply I64.unsigned_repr. change I64.max_unsigned with (2^64-1).
  pose proof (range x). lia.
Qed.

Lemma end_exact p n : w (stop_at p n) = u p + u n.
Proof.
  unfold stop_at, I64.add. rewrite !widened. apply I64.unsigned_repr.
  change I64.max_unsigned with (2^64-1). pose proof (range p). pose proof (range n). lia.
Qed.

Lemma le64_ok x y : decides (le64 x y) (w x <= w y).
Proof.
  unfold le64, I64.ltu. destruct (Coqlib.zlt (w y) (w x)); [right|left];
    split; try reflexivity; lia.
Qed.

Lemma zero_ok x : decides (iszero x) (u x = 0).
Proof.
  pose proof (equal I32.zero x) as H. change (u I32.zero) with 0 in H.
  unfold iszero, decides in *. intuition congruence.
Qed.

Lemma unsigned_zero x : u x = 0 <-> x = I32.zero.
Proof.
  split; [intro H; rewrite <- (I32.repr_unsigned x), H|intros ->]; reflexivity.
Qed.

Lemma or_zero x y : I32.or x y = I32.zero <-> x = I32.zero /\ y = I32.zero.
Proof.
  split.
  - intro H. split.
    + rewrite <- (I32.and_or_absorb x y), H. apply I32.and_zero.
    + rewrite <- (I32.and_or_absorb y x), (I32.or_commut y x), H. apply I32.and_zero.
  - intros [-> ->]. reflexivity.
Qed.

Lemma aligned3_ok p q r :
  decides (aligned3 p q r) (u p mod 8 = 0 /\ u q mod 8 = 0 /\ u r mod 8 = 0).
Proof.
  unfold aligned3. rewrite !I32.and_or_distrib_l.
  pose proof (zero_ok (I32.or (I32.or (I32.and p (I32.repr 7))
    (I32.and q (I32.repr 7))) (I32.and r (I32.repr 7)))) as H.
  unfold decides in H. rewrite !unsigned_zero, !or_zero, <- !unsigned_zero, !aligned in H.
  unfold decides. rewrite <- unsigned_zero. tauto.
Qed.

Definition fits64 p n := le64 (stop_at p n) (I64.repr (2^32)).
Definition ends_before p n q := le64 (stop_at p n) (widen q).

Lemma fits64_ok p n : decides (fits64 p n) (u p + u n <= 2^32).
Proof.
  pose proof (le64_ok (stop_at p n) (I64.repr (2^32))) as H.
  rewrite end_exact in H. exact H.
Qed.
Lemma ends_before_ok p n q : decides (ends_before p n q) (u p + u n <= u q).
Proof.
  pose proof (le64_ok (stop_at p n) (widen q)) as H.
  rewrite end_exact, widened in H. exact H.
Qed.

(* Input length is checked separately, so only output and scratch
   can be empty in a valid layout. *)
Definition separated empty p m q n :=
  calc Bor (calc Bor empty (ends_before p m q)) (ends_before q n p).
Definition valid_word p l q n r k :=
  let size := I32.repr 32 in
  let v := calc Band (calc Eq l size) (aligned3 p q r) in
  let v := calc Band v (fits64 p size) in
  let v := calc Band v (fits64 q n) in
  let v := calc Band v (fits64 r k) in
  let v := calc Band v (separated (iszero n) p size q n) in
  let v := calc Band v (separated (iszero k) p size r k) in
  calc Band v (separated (calc Bor (iszero n) (iszero k)) q n r k).

Lemma separated_ok empty (P : Prop) p m q n :
  decides empty P ->
  decides (separated empty p m q n) ((P \/ u p + u m <= u q) \/ u q + u n <= u p).
Proof.
  intro H. apply either; [apply either; [exact H|apply ends_before_ok]|apply ends_before_ok].
Qed.

Lemma hash_valid_ok p l q n r k :
  decides (valid_word p l q n r k) (regions p l q n r k).
Proof.
  pose (size := I32.repr 32).
  pose proof (both _ _ _ _ (equal l size) (aligned3_ok p q r)) as A.
  pose proof (both _ _ _ _ A (fits64_ok p size)) as B.
  pose proof (both _ _ _ _ B (fits64_ok q n)) as C.
  pose proof (both _ _ _ _ C (fits64_ok r k)) as D.
  pose proof (both _ _ _ _ D (separated_ok _ _ p size q n (zero_ok n))) as E.
  pose proof (both _ _ _ _ E (separated_ok _ _ p size r k (zero_ok k))) as F.
  pose proof (both _ _ _ _ F (separated_ok _ _ q n r k
    (either _ _ _ _ (zero_ok n) (zero_ok k)))) as H.
  clear A B C D E F. change (u size) with 32 in H.
  unfold decides, regions, in_bounds, disjoint. unfold decides in H.
  destruct H as [[V T]|[V T]]; [left|right]; split; try exact V.
  - destruct T as [[[[[[[L [P [Q R]]] B] C] D] E] F] G].
    rewrite L. repeat split; try assumption; tauto.
  - intros (L & [P B] & [Q C] & [R D] & E & F & G).
    rewrite L in B,E,F. apply T. repeat split; try assumption; tauto || intuition lia.
Qed.
Local Close Scope Z_scope.
