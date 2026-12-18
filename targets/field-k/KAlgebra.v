From Stdlib Require Import List Lia NArith ZArith Bool Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From Specs Require Import FieldKContract.
(* Relate the fixed-width Wasm operations to the unbounded contract. *)
Local Open Scope Z_scope.
Definition u := I64.unsigned.
Definition term x y := I64.mul x (I64.and y I64.one).
Definition advance_x x := I64.xor (I64.shl x I64.one)
  (I64.mul (I64.shru x (I64.repr 63)) (I64.repr 27)).
Definition advance_y y := I64.shru y I64.one.

Lemma range64 x : 0 <= u x < 2^64.
Proof. exact (I64.unsigned_range x). Qed.

Lemma xor_exact x y : u (I64.xor x y) = Z.lxor (u x) (u y).
Proof.
  unfold u, I64.xor. rewrite I64.unsigned_repr_eq.
  change I64.modulus with (2^64). apply Z.bits_inj. intro i.
  destruct (Z_lt_ge_dec i 64) as [H|H].
  - now apply Z.mod_pow2_bits_low.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite Z.lxor_spec.
    rewrite (Zbits.Ztestbit_above 64 (I64.unsigned x) i (range64 x) H),
            (Zbits.Ztestbit_above 64 (I64.unsigned y) i (range64 y) H). reflexivity.
Qed.

Lemma term_exact x y : u (term x y) = if Z.odd (u y) then u x else 0.
Proof.
  unfold term, I64.and. change (I64.unsigned I64.one) with (Z.ones 1).
  rewrite Z.land_ones by lia. change (2^1) with 2. rewrite Zmod_odd.
  unfold u. destruct (Z.odd (I64.unsigned y)).
  - now rewrite I64.mul_one.
  - rewrite I64.mul_zero. reflexivity.
Qed.

Lemma advance_x_exact x : u (advance_x x) = times_x (u x).
Proof.
  unfold advance_x, times_x. rewrite xor_exact.
  f_equal.
  - unfold u, I64.shl. rewrite I64.unsigned_repr_eq.
    change (2^64 - 1) with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity.
  - unfold I64.shru. change (I64.unsigned (I64.repr 63)) with 63.
    rewrite Z.testbit_odd. unfold u. rewrite Z.shiftr_div_pow2 by lia.
    assert (0 <= I64.unsigned x / 2^63 < 2).
    { split; [apply Z.div_pos; [apply range64|lia]|].
      apply Z.div_lt_upper_bound; [lia|exact (proj2 (range64 x))]. }
    destruct (Z.eq_dec (I64.unsigned x / 2^63) 0) as [->|H1]; [reflexivity|].
    replace (I64.unsigned x / 2^63) with 1 by lia. reflexivity.
Qed.

Lemma advance_y_exact y : u (advance_y y) = Z.shiftr (u y) 1.
Proof.
  unfold advance_y, u, I64.shru. change (I64.unsigned I64.one) with 1.
  apply I64.unsigned_repr. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (range64 y) as H. unfold u in H.
  change I64.max_unsigned with (2^64-1). change (2^1) with 2. split.
  - apply Z.div_pos; lia.
  - apply Z.lt_succ_r. rewrite Z.sub_1_r, Z.succ_pred. apply Z.div_lt_upper_bound; lia.
Qed.

Fixpoint result (n : nat) x y :=
  match n with
  | O => I64.zero
  | S k => I64.xor (term x y) (result k (advance_x x) (advance_y y))
  end.

Lemma result_exact n x y : u (result n x y) = accumulate n (u x) (u y).
Proof.
  revert x y. induction n; intros; [reflexivity|].
  cbn [result accumulate]. now rewrite xor_exact, term_exact, IHn,
    advance_x_exact, advance_y_exact.
Qed.
Local Close Scope Z_scope.

Local Notation "a ⊕ b" := (I64.xor a b) (at level 50, left associativity).
Local Notation "a ⊗ b" := (product a b) (at level 40, left associativity).
Local Abbreviation T := advance_x.
Local Abbreviation O64 := I64.zero.
Local Abbreviation E := I64.one.

Lemma u_inj x y : u x = u y -> x = y.
Proof. unfold u. intro H. rewrite <- (I64.repr_unsigned x), H. apply I64.repr_unsigned. Qed.

Lemma shuffle a b c d : (a ⊕ b) ⊕ (c ⊕ d) = (a ⊕ c) ⊕ (b ⊕ d).
Proof. rewrite !I64.xor_assoc, <- (I64.xor_assoc b), (I64.xor_commut b c).
  now rewrite I64.xor_assoc. Qed.

Lemma T_add a b : T (a ⊕ b) = T a ⊕ T b.
Proof.
  apply u_inj. rewrite advance_x_exact, !xor_exact, !advance_x_exact.
  unfold times_x. rewrite Z.shiftl_lxor, Z.lxor_spec.
  apply Z.bits_inj. intro i. rewrite !Z.lxor_spec, !Z.land_spec, !Z.lxor_spec.
  destruct (Z.testbit (u a) 63), (Z.testbit (u b) 63);
    cbn [xorb]; rewrite Z.testbit_0_l; destruct (Z.testbit (Z.shiftl (u a) 1) i),
    (Z.testbit (Z.shiftl (u b) 1) i), (Z.testbit (2^64-1) i),
    (Z.testbit 27 i); reflexivity.
Qed.

Lemma select x y : term x y = if Z.odd (u y) then x else O64.
Proof. apply u_inj. rewrite term_exact. destruct (Z.odd (u y)); reflexivity. Qed.

Lemma T_result n x y : T (result n x y) = result n (T x) y.
Proof.
  revert x y. induction n; intros; [reflexivity|].
  cbn [result]. rewrite T_add, IHn, !select. destruct (Z.odd (u y)); reflexivity.
Qed.

Lemma horner n x y : result (S n) x y =
  (if Z.odd (u y) then x else O64) ⊕ T (result n x (advance_y y)).
Proof. cbn [result]. now rewrite T_result, select. Qed.

Lemma expand_bit x : x = (if Z.odd (u x) then E else O64) ⊕ T (advance_y x).
Proof.
  apply u_inj. rewrite xor_exact, advance_x_exact, advance_y_exact.
  unfold times_x. rewrite Z.shiftr_spec by lia.
  rewrite (Zbits.Ztestbit_above 64 (u x) (63+1) (range64 x)) by lia.
  rewrite Z.lxor_0_r. change (2^64-1)%Z with (Z.ones 64).
  apply Z.bits_inj. intro i. rewrite Z.lxor_spec, Z.land_spec.
  destruct (Z_lt_ge_dec i 0) as [H|H].
  - now rewrite !Z.testbit_neg_r by lia.
  rewrite Z.shiftl_spec by lia.
  destruct (Z.eq_dec i 0) as [->|Hi].
  - rewrite (Z.testbit_neg_r (Z.shiftr (u x) 1) (0-1)) by lia. rewrite andb_false_l, xorb_false_r.
    rewrite Z.bit0_odd. destruct (Z.odd (u x)); reflexivity.
  - rewrite Z.shiftr_spec by lia. replace (i-1+1)%Z with i by lia.
    assert (B : Z.testbit (u (if Z.odd (u x) then E else O64)) i = false).
    { destruct (Z.odd (u x)); apply (Zbits.Ztestbit_above 1); try lia.
      - change (0 <= 1 < 2)%Z. lia.
      - change (0 <= 0 < 2)%Z. lia. }
    rewrite B, xorb_false_l. destruct (Z_lt_ge_dec i 64) as [L|L].
    + rewrite Z.ones_spec_low by lia. now rewrite andb_true_r.
    + now rewrite (Zbits.Ztestbit_above 64 (u x) i (range64 x) L).
Qed.

(* Horner evaluation at T reconstructs every bounded word from its bits. *)
Lemma reconstruct n y : (u y < 2 ^ Z.of_nat n)%Z -> result n E y = y.
Proof.
  revert y. induction n as [|n IH]; intros y Hy.
  - apply u_inj. change (0 = u y)%Z. pose proof (range64 y).
    change (u y < 1)%Z in Hy. lia.
  - rewrite horner, IH; [symmetry; apply expand_bit|].
    rewrite advance_y_exact, Z.shiftr_div_pow2 by lia.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hy by lia.
    apply Z.div_lt_upper_bound; [lia|]. change (2^1)%Z with 2%Z. lia.
Qed.

Lemma product_result x y : x ⊗ y = result 64 x y.
Proof.
  change (I64.repr (accumulate 64 (u x) (u y)) = result 64 x y).
  rewrite <- result_exact. apply I64.repr_unsigned.
Qed.

Lemma one_mul x : E ⊗ x = x.
Proof. rewrite product_result. apply reconstruct. exact (proj2 (range64 x)). Qed.

Lemma distribute x y z : (x ⊕ y) ⊗ z = (x ⊗ z) ⊕ (y ⊗ z).
Proof.
  rewrite !product_result. generalize 64%nat. intro n. revert z.
  induction n; intro z; [reflexivity|].
  rewrite !horner, IHn, T_add, shuffle.
  destruct (Z.odd (u z)); reflexivity.
Qed.

Lemma zero_mul x : O64 ⊗ x = O64.
Proof.
  rewrite <- (I64.xor_idem E), distribute. apply I64.xor_idem.
Qed.

(* Multiplication by z is linear and commutes with T. Move it through
   the accumulator, then specialize x to one to obtain commutativity. *)
Lemma move_factor x y z : (x ⊗ y) ⊗ z = (x ⊗ z) ⊗ y.
Proof.
  rewrite (product_result x y), (product_result (x ⊗ z) y).
  generalize 64%nat. intro n. revert x y.
  induction n; intros; [apply zero_mul|].
  cbn [result]. rewrite distribute, IHn, !select.
  rewrite (product_result x z), (product_result (T x) z), <- T_result.
  destruct (Z.odd (u y)); [now rewrite product_result|]. now rewrite zero_mul.
Qed.

Lemma commute x y : x ⊗ y = y ⊗ x.
Proof. pose proof (move_factor E x y) as H. now rewrite !one_mul in H. Qed.

Lemma assoc x y z : (x ⊗ y) ⊗ z = x ⊗ (y ⊗ z).
Proof. rewrite (commute x y), move_factor. apply commute. Qed.

Definition sq x := x ⊗ x.
Lemma sq_add x y : sq (x ⊕ y) = sq x ⊕ sq y.
Proof.
  unfold sq. rewrite distribute, (commute x (x ⊕ y)), (commute y (x ⊕ y)),
    !distribute, (commute y x), I64.xor_assoc, <- (I64.xor_assoc (x ⊗ y)),
    I64.xor_idem, (I64.xor_commut O64), I64.xor_zero. reflexivity.
Qed.
Lemma sq_mul x y : sq (x ⊗ y) = sq x ⊗ sq y.
Proof. unfold sq. rewrite <- assoc, (move_factor x y x), assoc. reflexivity. Qed.

(* Compute the absolute trace on the polynomial basis. Its image is
   binary and contains one, which will rule out nontrivial idempotents. *)
Fixpoint trace n x := match n with
| O => O64
| S k => x ⊕ trace k (sq x)
end.
Definition binary x := (u x <=? 1)%Z.
Fixpoint basis_check n b := match n with
| O => true
| S k => binary (trace 64 b) && basis_check k (T b)
end.
Lemma checked : basis_check 64 E = true.
Proof. vm_compute. reflexivity. Qed.
Lemma witness : trace 64 (I64.repr (2^61)) = E.
Proof. vm_compute. reflexivity. Qed.
