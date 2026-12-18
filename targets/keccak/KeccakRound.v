From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From PQAI Require Import Steps Determinacy Termination.
From Specs Require Import KeccakContract.
Import ListNotations.
Local Open Scope list_scope.
From PQAI Require Import KeccakSteps KeccakGuards KeccakMemory.
From PQAI Require Import KeccakOps.

(* Compile the round as three batches of expressions. Each batch reads
   a fixed snapshot of the locals until all its results are on the stack. *)
Inductive op64 := Xor | And64 | Rot.
Inductive term := Fetch (i : nat) | Lit64 (z : Z) | Pair (op : op64) (x y : term).
Definition opcode op := match op with Xor => BOI_xor | And64 => BOI_and | Rot => BOI_rotl end.
Definition calc op := match op with Xor => I64.xor | And64 => I64.and | Rot => I64.rol end.
Definition literal z := BI_const_num (VAL_int64 (I64.repr z)).
Fixpoint emit e :=
  match e with
  | Fetch i => [BI_local_get (N.of_nat i)]
  | Lit64 z => [literal z]
  | Pair op x y => emit x ++ emit y ++ [BI_binop T_i64 (Binop_i (opcode op))]
  end.
Fixpoint denote a e :=
  match e with
  | Fetch i => lane a i
  | Lit64 z => I64.repr z
  | Pair op x y => calc op (denote a x) (denote a y)
  end.
Fixpoint bounded n e :=
  match e with
  | Fetch i => Nat.ltb i n
  | Lit64 _ => true
  | Pair _ x y => bounded n x && bounded n y
  end.
Lemma code_app xs ys :
  to_e_list (xs ++ ys) = to_e_list xs ++ to_e_list ys.
Proof. unfold to_e_list. apply map_app. Qed.

Section Run.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.
Variable hs : host_state.
Variable s : store_record.
Variable K : frame -> list administrative_instruction -> Prop.
Hypothesis advance : progresses hs s K.

Lemma expr_code inst a e vs tail :
  bounded (List.length a) e = true ->
  K (Build_frame (List.map val a) inst) (v_to_e_list vs ++ v_to_e (val (denote a e)) :: tail) ->
  K (Build_frame (List.map val a) inst) (v_to_e_list vs ++ (to_e_list (emit e) ++ tail)).
Proof.
  revert vs tail. induction e as [i|z|op x IHx y IHy]; intros vs tail B H.
  - apply (get_step hs s K advance _ vs (N.of_nat i) (val (lane a i))); [|exact H].
    apply Nat.ltb_lt in B. unfold lookup_N. cbn [f_locs].
    rewrite Nat2N.id, nth_error_map. rewrite (nth_error_nth' _ (I64.zero : i64) B). reflexivity.
  - exact H.
  - apply andb_prop in B as [Bx By]. cbn [emit]. rewrite !code_app, <- !app_assoc.
    apply IHx; [exact Bx|]. rewrite <- stack_snoc. apply IHy; [exact By|].
    rewrite stack_snoc. apply (bin_step hs s K advance _ vs (denote a x) (denote a y)
      (opcode op) (denote a (Pair op x y))); [destruct op; reflexivity|exact H].
Qed.

Definition values a es := List.map (denote a) es.
Lemma many_code inst a es vs tail :
  forallb (bounded (List.length a)) es = true ->
  K (Build_frame (List.map val a) inst)
    (v_to_e_list (vs ++ List.map val (values a es)) ++ tail) ->
  K (Build_frame (List.map val a) inst)
    (v_to_e_list vs ++ (to_e_list (flat_map emit es) ++ tail)).
Proof.
  revert vs. induction es as [|e es IH]; intros vs B H.
  - rewrite app_nil_r in H. exact H.
  - apply andb_prop in B as [B B']. cbn [flat_map]. rewrite code_app, <- app_assoc.
    apply expr_code; [exact B|]. rewrite <- stack_snoc. apply IH; [exact B'|].
    rewrite <- app_assoc. exact H.
Qed.
End Run.

Definition parities :=
  List.map (fun x => fold_left (fun e y => Pair Xor e (Fetch (x + 5*y)))
    (seq 0 5) (Lit64 0)) (seq 0 5).
Definition rotations :=
  List.map (fun j => let i := source j in
    Pair Rot (Pair Xor (Fetch i) (Pair Xor (Fetch (26 + (i+4) mod 5))
      (Pair Rot (Fetch (26 + (i+1) mod 5)) (Lit64 1))))
      (Lit64 (Z.of_nat (nth i rho 0)))) indices.
Definition nonlinear :=
  List.map (fun i =>
    let row := fun n => Fetch (5 * (i / 5) + (i+n) mod 5) in
    let chi := Pair Xor (Fetch i) (Pair And64 (Pair Xor (row 1) (Lit64 (-1))) (row 2)) in
    if Nat.eqb i 0 then Pair Xor chi (Fetch 25) else chi) indices.
Definition round_body :=
  flat_map emit parities ++ sets 26 5 ++ flat_map emit rotations ++
  sets 0 25 ++ flat_map emit nonlinear.

Ltac unpack :=
  repeat match goal with
  | H : List.length ?xs = _ |- _ => destruct xs; cbn [List.length] in H;
    [try discriminate; clear H | first [discriminate | injection H as H]]
  end.
Lemma parity_values a extra : List.length a = 25 ->
  values (a ++ extra) parities = List.map (parity a) (seq 0 5).
Proof. intro L. unpack. reflexivity. Qed.
Lemma rotation_values a r : List.length a = 25 ->
  values (a ++ r :: List.map (parity a) (seq 0 5)) rotations = linear a.
Proof.
  intro L. unfold linear. remember (List.map (parity a) (seq 0 5)) as c.
  assert (C : List.length c = 5) by (rewrite Heqc, length_map; reflexivity).
  clear Heqc. unpack. reflexivity.
Qed.
Lemma nonlinear_values a z c :
  values (linear a ++ I64.repr z :: c) nonlinear = round a z.
Proof.
  unfold round. remember (linear a) as b.
  assert (B : List.length b = 25) by (rewrite Heqb; unfold linear; rewrite length_map; reflexivity).
  clear Heqb. unpack. reflexivity.
Qed.

Section Round.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.
Variable hs : host_state.
Variable s : store_record.
Variable K : frame -> list administrative_instruction -> Prop.
Hypothesis advance : progresses hs s K.

Lemma replace_locals inst pre old post xs j n tail :
  List.length pre = j -> List.length old = n -> List.length xs = n ->
  K (Build_frame (List.map val (pre ++ xs ++ post)) inst) tail ->
  K (Build_frame (List.map val (pre ++ old ++ post)) inst)
    (v_to_e_list (List.map val xs) ++ (to_e_list (sets j n) ++ tail)).
Proof.
  intros <- <- L. rewrite !map_app.
  pose proof (install hs s K advance inst (List.map val pre) (List.map val old)
    (List.map val post) [] xs tail) as H.
  rewrite !length_map, L in H. exact (H eq_refl).
Qed.

Lemma round_run inst a z :
  List.length a = 25 ->
  (forall f, K f (v_to_e_list (List.map val (round a z)))) ->
  K (Build_frame (List.map val (a ++ I64.repr z :: repeat I64.zero 5)) inst)
    (to_e_list round_body).
Proof.
  intros L H. unfold round_body. rewrite !code_app.
  apply (many_code hs s K advance inst (a ++ I64.repr z :: repeat I64.zero 5) parities []);
    [rewrite length_app, L; reflexivity|].
  rewrite parity_values by exact L.
  pose (c := List.map (parity a) (seq 0 5)).
  assert (C : List.length c = 5) by (unfold c; rewrite length_map; reflexivity).
  pose proof (replace_locals inst (a ++ [I64.repr z]) (repeat I64.zero 5) [] c 26 5)
    as P. rewrite <- !app_assoc, !app_nil_r in P.
  eapply P; [rewrite length_app, L; reflexivity|reflexivity|exact C|].
  apply (many_code hs s K advance inst (a ++ I64.repr z :: c) rotations []);
    [rewrite length_app, L; cbn [List.length]; rewrite C; reflexivity|].
  unfold c. rewrite rotation_values by exact L.
  apply (replace_locals inst [] a (I64.repr z :: c) (linear a) 0 25);
    [reflexivity|exact L|unfold linear; rewrite length_map; reflexivity|].
  rewrite <- (app_nil_r (to_e_list (flat_map emit nonlinear))).
  apply (many_code hs s K advance inst (linear a ++ I64.repr z :: c) nonlinear []);
    [rewrite length_app; unfold linear; rewrite length_map; reflexivity|].
  rewrite nonlinear_values, app_nil_r. apply H.
Qed.
End Round.
