(* Adapted from field-e/FieldEGuards.v for 200 bytes and additional locals. *)
From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem.
From PQAI Require Import Steps Determinacy Termination.
From Specs Require Import KeccakContract.
Import ListNotations.
Local Open Scope list_scope.

From PQAI Require Import KeccakSteps.
Section Body.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Lemma rel_code goal hs s caller inner vs x y op tail :
  finishes goal (running hs s caller inner (v_to_e_list vs ++
    i32_value (wasm_bool (app_relop (Relop_i op) (VAL_int32 x) (VAL_int32 y))) :: tail)) ->
  finishes goal (running hs s caller inner (v_to_e_list vs ++
    i32_value x :: i32_value y :: AI_basic (BI_relop T_i32 (Relop_i op)) :: tail)).
Proof.
  eapply (running_step _ (step _)) with (i := BI_relop T_i32 (Relop_i op)); [|exact I| |].
  - rewrite focus_values. reflexivity.
  - exact (relop_i32_step (hs,s) inner vs x y op _ tail eq_refl).
  - intros hs' s' f' es' H.
    assert (F : focus (v_to_e_list vs ++ i32_value x :: i32_value y ::
      AI_basic (BI_relop T_i32 (Relop_i op)) :: tail) =
      Some (v_to_e_list vs ++ [i32_value x; i32_value y], AI_basic (BI_relop T_i32 (Relop_i op)), tail))
      by (rewrite focus_values; reflexivity).
    destruct (invert_step _ _ _ _ _ _ _ _ H _ _ _ F I)
      as (pre & pop & push & E & -> & [-> ->] & -> & v & w & -> & ->).
    apply app_two in E as (<- & X & Y). injection X as <-. injection Y as <-. repeat split.
Qed.
End Body.

(* Reify the straight-line guard expressions once. eval_code proves that
   their instruction sequences leave the computed word on the stack,
   preserving any prefix, including the pending error result. *)
Inductive oper := Band | Bor | Sub | Eq | Le | Lt.
Inductive expr :=
| Get (j : N)
| Lit (n : Z)
| Bin (op : oper) (x y : expr).

Definition binop b := BI_binop T_i32 (Binop_i b).
Definition relop r := BI_relop T_i32 (Relop_i r).
Definition instr op :=
  match op with
  | Band => binop BOI_and | Bor => binop BOI_or | Sub => binop BOI_sub
  | Eq => relop ROI_eq | Le => relop (ROI_le SX_U) | Lt => relop (ROI_lt SX_U)
  end.

Definition calc op x y :=
  match op with
  | Band => I32.and x y | Bor => I32.or x y | Sub => I32.sub x y
  | Eq => wasm_bool (I32.eq x y) | Le => wasm_bool (negb (I32.ltu y x))
  | Lt => wasm_bool (I32.ltu x y)
  end.

Fixpoint compile e :=
  match e with
  | Get j => [BI_local_get j]
  | Lit n => [BI_const_num (VAL_int32 (I32.repr n))]
  | Bin op x y => compile x ++ compile y ++ [instr op]
  end.

Fixpoint eval (args : list I32.int) e :=
  match e with
  | Get j => nth (N.to_nat j) args I32.zero
  | Lit n => I32.repr n
  | Bin op x y => calc op (eval args x) (eval args y)
  end.

Fixpoint scoped (n : nat) e : Prop :=
  match e with
  | Get j => N.to_nat j < n
  | Lit _ => True
  | Bin _ x y => scoped n x /\ scoped n y
  end.

Section Expressions.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* The i32 counterpart of Termination.binop_i64_code. *)
Lemma binop_i32_code goal hs s caller inner vs x y op z tail :
  app_binop (Binop_i op) (VAL_int32 x) (VAL_int32 y) = Some (VAL_int32 z) ->
  finishes goal (running hs s caller inner (v_to_e_list vs ++ i32_value z :: tail)) ->
  finishes goal (running hs s caller inner
    (v_to_e_list vs ++ i32_value x :: i32_value y :: AI_basic (BI_binop T_i32 (Binop_i op)) :: tail)).
Proof.
  intro Hz. eapply (running_step _ (step _)) with (i := BI_binop T_i32 (Binop_i op)); [| exact I | |].
  - rewrite focus_values. reflexivity.
  - exact (binop_i32_step (hs, s) inner vs x y op z tail Hz).
  - intros hs' s' f' es' Hstep.
    destruct (step_focus _ _ _ _ _ _ _ _ Hstep) as (b & r & a & Hf & Hallowed).
    rewrite focus_values in Hf. cbn in Hf. injection Hf as <- <- <-.
    destruct Hallowed as (-> & -> & -> & below & v1 & v2 & Hbefore & ->).
    apply app_two in Hbefore as (<- & H1 & H2).
    injection H1 as <-. injection H2 as <-. now rewrite Hz.
Qed.

Lemma calc_code goal hs s caller inner vs x y op tail :
  finishes goal (running hs s caller inner
    (v_to_e_list vs ++ i32_value (calc op x y) :: tail)) ->
  finishes goal (running hs s caller inner
    (v_to_e_list vs ++ i32_value x :: i32_value y :: AI_basic (instr op) :: tail)).
Proof.
  intro H. destruct op.
  - apply (binop_i32_code _ hs s caller inner vs x y BOI_and (I32.and x y)); [reflexivity|auto].
  - apply (binop_i32_code _ hs s caller inner vs x y BOI_or (I32.or x y)); [reflexivity|auto].
  - apply (binop_i32_code _ hs s caller inner vs x y BOI_sub (I32.sub x y)); [reflexivity|auto].
  - apply (rel_code _ hs s caller inner vs x y ROI_eq). exact H.
  - apply (rel_code _ hs s caller inner vs x y (ROI_le SX_U)). exact H.
  - apply (rel_code _ hs s caller inner vs x y (ROI_lt SX_U)). exact H.
Qed.

Lemma stack_snoc vs v tail :
  v_to_e_list (vs ++ [v]) ++ tail = v_to_e_list vs ++ v_to_e v :: tail.
Proof. unfold v_to_e_list. rewrite map_app, <- app_assoc. reflexivity. Qed.

Lemma eval_code goal hs s caller inner extra args e vs tail :
  f_locs inner = List.map word args ++ extra ->
  scoped (List.length args) e ->
  finishes goal (running hs s caller inner
    (v_to_e_list vs ++ i32_value (eval args e) :: tail)) ->
  finishes goal (running hs s caller inner
    (v_to_e_list vs ++ (to_e_list (compile e) ++ tail))).
Proof.
  intro Hargs. revert vs tail. induction e as [j|n|op x IHx y IHy]; intros vs tail Hsc Hnext.
  - apply (local_get_code _ (step _) hs s caller inner vs j (word (eval args (Get j))));
      [|exact Hnext].
    rewrite Hargs. unfold lookup_N. rewrite nth_error_app1 by (rewrite length_map; exact Hsc). rewrite nth_error_map, (nth_error_nth' _ I32.zero Hsc).
    reflexivity.
  - exact Hnext.
  - destruct Hsc as [Hx Hy]. cbn [compile]. unfold to_e_list.
    rewrite !map_app, <- !app_assoc.
    apply IHx; [exact Hx|].
    change (finishes goal (running hs s caller inner
      (v_to_e_list vs ++ v_to_e (word (eval args x)) ::
        (to_e_list (compile y) ++ AI_basic (instr op) :: tail)))).
    rewrite <- stack_snoc. apply IHy; [exact Hy|].
    rewrite stack_snoc. apply (calc_code _ hs s caller inner vs (eval args x) (eval args y) op).
    exact Hnext.
Qed.
End Expressions.

(* Unsigned checks use subtraction only where its mathematical meaning
   is known. A zero length is valid even when the start is nonzero. *)
Definition zero e := Bin Eq e (Lit 0).
Definition fits p n :=
  Bin Band (zero (Bin Band p (Lit 7)))
    (Bin Bor (zero n) (Bin Le p (Bin Sub (Lit 0) n))).
Definition before p n q := Bin Band (Bin Le p q) (Bin Le n (Bin Sub q p)).
Definition apart p m q n :=
  Bin Bor (Bin Bor (Bin Bor (zero m) (zero n)) (before p m q)) (before q n p).
Definition valid :=
  let p := Get 0%N in let m := Get 1%N in
  let q := Get 2%N in let n := Get 3%N in
  let r := Get 4%N in let k := Get 5%N in
  let v := Bin Eq m (Lit 200) in
  let v := Bin Band v (fits p m) in
  let v := Bin Band v (fits q n) in
  let v := Bin Band v (fits r k) in
  let v := Bin Band v (apart p m q n) in
  let v := Bin Band v (apart p m r k) in
  Bin Band v (apart q n r k).
Definition short := Bin Lt (Get 3%N) (Lit 200).

Definition decides v (P : Prop) := (v = I32.one /\ P) \/ (v = I32.zero /\ ~ P).
Lemma both a b P Q : decides a P -> decides b Q -> decides (calc Band a b) (P /\ Q).
Proof. intros [[-> ?]|[-> ?]] [[-> ?]|[-> ?]]; [left|right|right|right]; split; try reflexivity; tauto. Qed.
Lemma either a b P Q : decides a P -> decides b Q -> decides (calc Bor a b) (P \/ Q).
Proof. intros [[-> ?]|[-> ?]] [[-> ?]|[-> ?]]; [left|left|left|right]; split; try reflexivity; tauto. Qed.

Local Open Scope Z_scope.
Local Abbreviation u := I32.unsigned.
Lemma range x : 0 <= u x < 2^32.
Proof. exact (I32.unsigned_range x). Qed.
Lemma equal a b : decides (calc Eq a b) (u a = u b).
Proof. cbn [calc]. unfold I32.eq. destruct (Coqlib.zeq (u a) (u b)); [left|right]; split; try reflexivity; assumption. Qed.
Lemma leq a b : decides (calc Le a b) (u a <= u b).
Proof. cbn [calc]. unfold I32.ltu. destruct (Coqlib.zlt (u b) (u a)); [right|left]; split; try reflexivity; lia. Qed.
Lemma less a b : decides (calc Lt a b) (u a < u b).
Proof. cbn [calc]. unfold I32.ltu. destruct (Coqlib.zlt (u a) (u b)); [left|right]; split; try reflexivity; lia. Qed.

Lemma aligned p : u (I32.and p (I32.repr 7)) = u p mod 8.
Proof.
  unfold I32.and. change (u (I32.repr 7)) with (Z.ones 3).
  rewrite Z.land_ones by lia. change (2^3) with 8.
  apply I32.unsigned_repr. change I32.max_unsigned with (2^32-1).
  pose proof (Z.mod_pos_bound (u p) 8 ltac:(lia)). lia.
Qed.

Lemma neg_length n : u n <> 0 -> u (I32.sub I32.zero n) = 2^32 - u n.
Proof.
  intro H. unfold I32.sub. rewrite I32.unsigned_repr_eq.
  change (u I32.zero) with 0. change I32.modulus with (2^32).
  pose proof (range n). symmetry. apply Z.mod_unique with (q := -1); lia.
Qed.

Lemma difference p q : u p <= u q -> u (I32.sub q p) = u q - u p.
Proof.
  intro H. unfold I32.sub. apply I32.unsigned_repr.
  change I32.max_unsigned with (2^32-1). pose proof (range p). pose proof (range q). lia.
Qed.

Lemma fits_ok args p n :
  decides (eval args (fits p n)) (in_bounds (eval args p) (eval args n)).
Proof.
  unfold fits, zero, in_bounds. cbn [eval]. apply both.
  - rewrite <- aligned. apply equal.
  - change (I32.repr 0) with I32.zero. change (calc Sub) with I32.sub.
    pose proof (either _ _ _ _ (equal (eval args n) I32.zero)
      (leq (eval args p) (I32.sub I32.zero (eval args n)))) as H.
    change (u I32.zero) with 0 in H. pose proof (range (eval args p)).
    destruct (Z.eq_dec (u (eval args n)) 0) as [E|E].
    + unfold decides in *. intuition lia.
    + rewrite neg_length in H by exact E. unfold decides in *. intuition lia.
Qed.

Lemma before_ok args p n q :
  decides (eval args (before p n q)) (u (eval args p) + u (eval args n) <= u (eval args q)).
Proof.
  unfold before. cbn [eval].
  pose proof (both _ _ _ _ (leq (eval args p) (eval args q))
    (leq (eval args n) (I32.sub (eval args q) (eval args p)))) as H.
  change (calc Sub) with I32.sub. pose proof (range (eval args n)).
  destruct (Z_le_dec (u (eval args p)) (u (eval args q))) as [E|E].
  - rewrite difference in H by exact E. unfold decides in *. intuition lia.
  - unfold decides in *. intuition lia.
Qed.

Lemma apart_ok args p m q n :
  decides (eval args (apart p m q n))
    (disjoint (eval args p) (eval args m) (eval args q) (eval args n)).
Proof.
  pose proof (either _ _ _ _
    (either _ _ _ _ (either _ _ _ _ (equal (eval args m) I32.zero)
      (equal (eval args n) I32.zero)) (before_ok args p m q)) (before_ok args q n p)) as H.
  change (u I32.zero) with 0 in H.
  unfold apart, zero, disjoint, decides in *. cbn [eval].
  change (I32.repr 0) with I32.zero. tauto.
Qed.

Lemma valid_ok p m q n r k :
  decides (eval [p;m;q;n;r;k] valid) (regions p m q n r k).
Proof.
  set (args := [p;m;q;n;r;k]).
  pose proof (both _ _ _ _ (both _ _ _ _ (both _ _ _ _
    (both _ _ _ _ (both _ _ _ _ (both _ _ _ _ (equal m (I32.repr 200))
      (fits_ok args (Get 0%N) (Get 1%N))) (fits_ok args (Get 2%N) (Get 3%N)))
      (fits_ok args (Get 4%N) (Get 5%N)))
      (apart_ok args (Get 0%N) (Get 1%N) (Get 2%N) (Get 3%N)))
      (apart_ok args (Get 0%N) (Get 1%N) (Get 4%N) (Get 5%N)))
      (apart_ok args (Get 2%N) (Get 3%N) (Get 4%N) (Get 5%N))) as H.
  change (u (I32.repr 200)) with 200 in H.
  unfold decides, regions. unfold decides in H.
  destruct H as [[E T]|[E T]]; [left|right]; split; try exact E;
    unfold args in T; cbn [eval nth N.to_nat Pos.to_nat] in T; tauto.
Qed.
Local Close Scope Z_scope.
Section Branch.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Lemma branch_code goal hs s caller inner w (c : bool) tail :
  finishes goal (running hs s caller inner
    (i32_value w :: (if c then br :: tail else tail))) ->
  finishes goal (running hs s caller inner
    (i32_value w :: i32_value (wasm_bool c) :: AI_basic (BI_br_if 0%N) :: tail)).
Proof.
  eapply (running_step _ (step _)) with (i := BI_br_if 0%N); [reflexivity|exact I| |].
  - eapply r_label with (lh := LH_base [word w] tail)
      (es := [i32_value (wasm_bool c); AI_basic (BI_br_if 0%N)])
      (es' := if c then [br] else []).
    + destruct c; apply r_simple; [apply rs_br_if_true; discriminate|apply rs_br_if_false; reflexivity].
    + reflexivity.
    + destruct c; reflexivity.
  - intros hs' s' f' es' H.
    destruct (invert_step _ _ _ _ _ _ _ _ H [i32_value w;i32_value (wasm_bool c)]
      (AI_basic (BI_br_if 0%N)) tail eq_refl I)
      as (pre & pop & push & E & -> & [-> ->] & -> & x & -> & T).
    change ([i32_value w] ++ [i32_value (wasm_bool c)] = pre ++ [i32_value x]) in E.
    apply app_inj_tail in E as [<- V]. injection V as <-.
    destruct T as [[C ->]|[C ->]]; destruct c; try contradiction; try discriminate; repeat split.
Qed.

Lemma drop_code goal hs s caller inner w tail :
  finishes goal (running hs s caller inner tail) ->
  finishes goal (running hs s caller inner (i32_value w :: AI_basic BI_drop :: tail)).
Proof.
  eapply (running_step _ (step _)) with (i := BI_drop); [reflexivity|exact I| |].
  - eapply r_label with (lh := LH_base [] tail)
      (es := [i32_value w; AI_basic BI_drop]) (es' := []); try reflexivity.
    apply r_simple. exact (rs_drop (word w)).
  - intros hs' s' f' es' H.
    destruct (invert_step _ _ _ _ _ _ _ _ H [i32_value w] (AI_basic BI_drop) tail eq_refl I)
      as (pre & pop & push & E & -> & [-> ->] & -> & v & -> & ->).
    change ([] ++ [i32_value w] = pre ++ [v_to_e v]) in E.
    apply app_inj_tail in E as [<- _]. repeat split.
Qed.

(* Branching to the outermost label returns exactly the saved error code. *)
Lemma branch_result (goal : state -> Prop) hs s caller inner w tail :
  goal (hs,s,caller,[i32_value w]) ->
  finishes goal (running hs s caller inner (i32_value w :: br :: tail)).
Proof.
  intro Hdone. eapply (forced _ (step _)) with
    (next := (hs,s,caller,[AI_frame 1 inner [i32_value w]])).
  - apply r_frame, r_simple.
    eapply rs_br with (lh := LH_base [] tail) (vs := [i32_value w]); reflexivity.
  - intros [[[hs' s'] f'] es'] Hframe.
    destruct (step_focus _ _ _ _ _ _ _ _ Hframe) as (b & r & a & Hf & Hallowed).
    cbn [focus is_const e_to_v_opt] in Hf. injection Hf as <- <- <-.
    cbn [allowed app] in Hallowed.
    destruct Hallowed as [(-> & inner' & body' & Hlabel & ->) |
      (_ & _ & _ & [[Hc _] | [Hc | (k & hole & vs & jump & Hvs & Hjump & Hc)]])].
    + destruct (invert_step _ _ _ _ _ _ _ _ Hlabel []
        (AI_label 1 [] (i32_value w :: br :: tail)) [] eq_refl I)
        as (pre & pop & push & E & -> & _ &
          [(body & Hbody)|[Hc|[Hc|(-> & -> & -> & -> & k & hole & vs & Hvs & Hlen & Hb & ->)]]]).
      * destruct (invert_step _ _ _ _ _ _ _ _ Hbody [i32_value w] br tail eq_refl I)
          as (? & ? & ? & _ & _ & _ & F). contradiction.
      * discriminate.
      * discriminate.
      * rewrite app_nil_r in E. subst pre.
        destruct (focus_jump _ hole vs (AI_basic (BI_br (N.of_nat k))) Hvs eq_refl)
          as (p & red & t & Hfocus & Hr).
        rewrite <- Hb in Hfocus. cbn in Hfocus. injection Hfocus as <- <- <-.
        destruct Hr as [Hj | (? & ? & ? & ? & Hj)]; [|discriminate].
        destruct hole as [ws rest|]; [|discriminate].
        destruct vs as [|v [|v' vs]]; try discriminate.
        destruct ws as [|z ws].
        -- cbn in Hb. injection Hb as <- _. reflexivity.
        -- destruct ws as [|z2 ws]; cbn in Hb; injection Hb as _ H _ .
           ++ subst v. discriminate.
           ++ apply (f_equal is_const) in H. rewrite value_is_const in H. discriminate.
    + discriminate.
    + discriminate.
    + exfalso. assert (Hnot : is_const jump = false)
        by (destruct Hjump as [-> | [a ->]]; reflexivity).
      destruct (focus_jump _ hole vs jump Hvs Hnot) as (b & r & a & Hf & Hr).
      rewrite <- Hc in Hf. cbn in Hf. injection Hf as <- <- <-.
      destruct Hr as [<- | (n & es & j & hole' & Hr)].
      * destruct Hjump as [Hj | [a Hj]]; discriminate.
      * injection Hr as _ _ Hcode.
        destruct (focus_jump _ hole' vs jump Hvs Hnot) as (? & ? & ? & F & R).
        rewrite <- Hcode in F. cbn in F. injection F as <- <- <-.
        destruct R as [<-|(? & ? & ? & ? & R)]; [destruct Hjump as [?|[? ?]]|]; discriminate.
  - pose (v := word w).
    change (finishes goal (hs,s,caller,[AI_frame 1 inner [v_to_e v]])).
    eapply (forced _ (step _)) with (next := (hs, s, caller, [v_to_e v])).
    + apply r_simple, rs_local_const; reflexivity.
    + intros [[[hs' s'] f'] es'] Hframe.
      destruct (step_focus _ _ _ _ _ _ _ _ Hframe) as (b & r & a & Hf & Hallowed).
      cbn in Hf. injection Hf as <- <- <-. cbn [allowed app] in Hallowed.
      destruct Hallowed as [(_ & inner' & body' & Hbody & _) |
        (-> & -> & -> & [[_ ->] | [Hc | (k & hole & vs & jump & Hvs & Hjump & Hc)]])].
      * exfalso. exact (values_stop _ _ _ [v] (_, _, _, _) Hbody).
      * reflexivity.
      * discriminate.
      * exfalso. apply (value_no_jump v _ hole vs jump) in Hc; [exact Hc | exact Hvs |].
        destruct Hjump as [-> | [a ->]]; reflexivity.
    + apply done; [exact Hdone|]. intro t. exact (values_stop hs s caller [v] t).
Qed.
End Branch.
