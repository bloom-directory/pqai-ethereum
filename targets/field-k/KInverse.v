From Stdlib Require Import ZArith Lia Bool.
From Specs Require Import FieldKContract.
From PQAI Require Import KAlgebra.

Local Notation "a ⊕ b" := (I64.xor a b) (at level 50, left associativity).
Local Notation "a ⊗ b" := (product a b) (at level 40, left associativity).
Local Abbreviation O64 := I64.zero.
Local Abbreviation E := I64.one.

Lemma trace_add n x y : trace n (x ⊕ y) = trace n x ⊕ trace n y.
Proof.
  revert x y. induction n; intros; [reflexivity|].
  cbn [trace]. rewrite sq_add, IHn. apply shuffle.
Qed.
Lemma trace_zero n : trace n O64 = O64.
Proof.
  induction n; [reflexivity|]. cbn [trace]. change (sq O64) with O64.
  now rewrite IHn.
Qed.
Lemma small x : binary x = true -> x = O64 \/ x = E.
Proof.
  unfold binary. rewrite Z.leb_le. pose proof (range64 x). intro Hx.
  destruct (Z.eq_dec (u x) 0).
  - left. now apply u_inj.
  - right. apply u_inj. change (u x = 1)%Z. lia.
Qed.
Lemma trace_result n b y :
  basis_check n b = true -> binary (trace 64 (result n b y)) = true.
Proof.
  revert b y. induction n; intros b y H.
  - change (binary (trace 64 O64) = true). rewrite trace_zero. reflexivity.
  - cbn [basis_check] in H. apply andb_true_iff in H as [Hb Hrest].
    cbn [result]. rewrite trace_add, select.
    specialize (IHn _ (advance_y y) Hrest).
    destruct (Z.odd (u y)).
    + destruct (small _ Hb) as [->| ->]; destruct (small _ IHn) as [->| ->]; reflexivity.
    + rewrite trace_zero, I64.xor_commut, I64.xor_zero. exact IHn.
Qed.

Lemma trace_binary x : trace 64 x = O64 \/ trace 64 x = E.
Proof. apply small. rewrite <- (one_mul x), product_result. apply trace_result. exact checked. Qed.

Lemma trace_scale n a x : sq x = x -> trace n (a ⊗ x) = trace n a ⊗ x.
Proof.
  intro H. revert a. induction n; intros; [symmetry; apply zero_mul|].
  cbn [trace]. now rewrite sq_mul, H, IHn, distribute.
Qed.

(* For any idempotent x, trace(a*x) = trace(a)*x. Taking a with trace
   one forces x itself to be binary. No field axiom is needed. *)
Lemma fixed x : sq x = x -> x = O64 \/ x = E.
Proof.
  intro H. pose proof (trace_binary (I64.repr (2^61) ⊗ x)) as B.
  now rewrite trace_scale, witness, one_mul in B by assumption.
Qed.

Fixpoint frob n x := match n with
| O => x
| S k => frob k (sq x)
end.
(* Consecutive squares cancel in pairs. Since the trace is binary,
   its square equals itself, leaving x = frob 64 x. *)
Lemma telescope n x : trace n x ⊕ sq (trace n x) = x ⊕ frob n x.
Proof.
  revert x. induction n; intro x; [cbn [frob]; rewrite (I64.xor_idem x); reflexivity|].
  cbn [trace frob]. rewrite sq_add, shuffle, IHn, I64.xor_assoc,
    <- (I64.xor_assoc (sq x)), I64.xor_idem, (I64.xor_commut O64), I64.xor_zero.
  reflexivity.
Qed.
Lemma period x : frob 64 x = x.
Proof.
  pose proof (telescope 64 x) as H.
  assert (Hx : x ⊕ frob 64 x = O64).
  { rewrite <- H. destruct (trace_binary x) as [->| ->]; reflexivity. }
  apply (f_equal (I64.xor x)) in Hx. rewrite <- I64.xor_assoc,
    I64.xor_idem, (I64.xor_commut O64), !I64.xor_zero in Hx. exact Hx.
Qed.

(* Each iteration moves x^(2^k-1) to x^(2^(k+1)-1). *)
Fixpoint chain n x acc := match n with
| O => acc
| S k => chain k x (sq acc ⊗ x)
end.
Definition inverse x := sq (chain 62 x x).

Lemma chain_power n x a : chain n x a ⊗ x = frob n (a ⊗ x).
Proof.
  revert a. induction n; intro a; [reflexivity|].
  cbn [chain frob]. rewrite IHn, sq_mul, assoc. reflexivity.
Qed.
Lemma frob_sq n x : frob n (sq x) = sq (frob n x).
Proof. revert x. induction n; intros; [reflexivity|]. apply IHn. Qed.

Lemma inverse_correct x : inverse_result x (inverse x).
Proof.
  unfold inverse_result. fold (u x).
  destruct (Z.eqb_spec (u x) 0) as [Hx|Hx].
  - assert (x = O64) by (apply u_inj; exact Hx). subst x.
    unfold inverse. assert (Hz : forall n, chain n O64 O64 = O64).
    { induction n; [reflexivity|]. exact IHn. }
    rewrite Hz. reflexivity.
  (* The product p fixes x. Thus p² = p, and p = 0 would force x = 0. *)
  - assert (H : (x ⊗ inverse x) ⊗ x = x).
    { unfold inverse. rewrite (commute x), assoc.
      change (sq (chain 62 x x) ⊗ sq x = x).
      rewrite <- sq_mul, chain_power, <- frob_sq. exact (period x). }
    assert (B : sq (x ⊗ inverse x) = x ⊗ inverse x).
    { unfold sq. now rewrite <- assoc, H. }
    destruct (fixed _ B) as [Hz|Ho]; [|exact Ho].
    rewrite Hz, zero_mul in H. subst x. exfalso. apply Hx. reflexivity.
Qed.

(* In leanVM's addition chain t(k) = x^(2^k - 1). The old recurrence
   provides the specification t(k+1) = chain k x x. A factor already
   present in the accumulator is squared once per remaining step. *)
Lemma chain_factor n x a b :
  chain n x (a ⊗ b) = frob n a ⊗ chain n x b.
Proof.
  revert a b. induction n; intros; [reflexivity|].
  cbn [chain frob]. rewrite sq_mul, assoc. apply IHn.
Qed.

Lemma chain_append n m x a :
  chain n x (chain m x a) = chain (m + n) x a.
Proof.
  revert a. induction m; intro a; [reflexivity|].
  cbn [chain Nat.add]. apply IHm.
Qed.

(* Join t(m+1) and t(n+1) with n+1 squarings and one multiplication. *)
Lemma join_powers m n x :
  frob (S n) (chain m x x) ⊗ chain n x x = chain (m + S n) x x.
Proof.
  rewrite <- chain_append. cbn [chain frob]. symmetry. apply chain_factor.
Qed.
