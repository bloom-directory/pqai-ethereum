From Stdlib Require Import List Lia NArith ZArith Bool Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From PQAI Require Import ArtifactBytes Steps Determinacy Termination.
From Specs Require Import FieldKContract.
Import ListNotations.
Local Open Scope list_scope.

Section Addition.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition add_function :=
  Build_module_func 0%N [] [BI_local_get 0%N; BI_local_get 1%N; BI_binop T_i64 (Binop_i BOI_xor)].

Lemma add_finishes hs s caller a inst x y :
  lookup_N (s_funcs s) a = Some (FC_func_native signature inst add_function) ->
  finishes (hs, s, caller, v_to_e_list [word (sum x y)])
           (hs, s, caller, v_to_e_list [word x; word y] ++ [AI_invoke a]).
Proof.
  intro Ha.
  eapply (native_call _ (step _)) with (args := [word x; word y]) (defaults := []);
    [exact Ha | reflexivity | reflexivity |].
  apply (local_get_code _ (step _) hs s caller _ [] 0%N (word x)); [reflexivity |].
  apply (local_get_code _ (step _) hs s caller _ [word x] 1%N (word y)); [reflexivity |].
  apply (binop_i64_code _ (step _) hs s caller _ [] x y BOI_xor (sum x y) []); [reflexivity |].
  apply (returned _ (step _)). apply done.
Qed.

(* A linked export reaches the function the module declares at that index. *)
Lemma linked_function label m s inst a index fn :
  linked label m s inst a ->
  (forall i, exported_as label m i -> i = index) ->
  lookup_N (mod_funcs m) index = Some fn ->
  lookup_N (mod_types m) (modfunc_type fn) = Some signature ->
  lookup_N (s_funcs s) a = Some (FC_func_native signature inst fn).
Proof.
  intros (_ & Hfuncs & i & Hexport & Ha) Hunique Hfn Htype.
  rewrite (Hunique i Hexport) in Ha. clear i Hexport Hunique.
  unfold lookup_N in Hfn, Ha. revert Hfn Ha. generalize (N.to_nat index) as n.
  induction Hfuncs as [| g b gs bs (ty & Hty & Hb) _ IH]; intros [| n]; cbn; try discriminate.
  - intros Hg Hb'. injection Hg as ->. injection Hb' as ->. congruence.
  - exact (IH n).
Qed.

Lemma linked_at ty label m s inst a index fn :
  linked label m s inst a ->
  (forall i, exported_as label m i -> i = index) ->
  lookup_N (mod_funcs m) index = Some fn ->
  lookup_N (mod_types m) (modfunc_type fn) = Some ty ->
  lookup_N (s_funcs s) a = Some (FC_func_native ty inst fn).
Proof.
  intros (_ & Hfuncs & i & Hexport & Ha) Hunique Hfn Htype.
  rewrite (Hunique i Hexport) in Ha. clear i Hexport Hunique.
  unfold lookup_N in Hfn, Ha. revert Hfn Ha. generalize (N.to_nat index) as n.
  induction Hfuncs as [| g b gs bs (found & Hty & Hb) _ IH]; intros [| n]; cbn; try discriminate.
  - intros Hg Hb'. injection Hg as ->. injection Hb' as ->. congruence.
  - exact (IH n).
Qed.
End Addition.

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

Section Multiplication.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.
Ltac find_focus :=
  repeat first [progress cbn [focus] | rewrite value_is_const];
  cbn [is_const e_to_v_opt focus app].

(* A local.set is the only instruction here that changes the inner frame. *)
Lemma set_focus hs s f es hs' s' f' es' :
  reduce hs s f es hs' s' f' es' ->
  forall b j a, focus es = Some (b, AI_basic (BI_local_set j), a) ->
    hs' = hs /\ s' = s /\ f_inst f' = f_inst f /\
    exists below v vd, b = below ++ [v_to_e v] /\ es' = below ++ a /\
      f_locs f' = seq.set_nth vd (f_locs f) (N.to_nat j) v.
Proof.
  intro Hstep. induction Hstep; change (@seq.cat) with (@app) in *.
  1: destruct H; change (@seq.cat) with (@app) in *; find_focus; try discriminate.
  all: try solve [find_focus; discriminate].
  all: try solve [rewrite focus_const by assumption; find_focus; discriminate].
  all: try solve [subst; rewrite focus_values; find_focus; discriminate].
  - destruct (focus_base lh [AI_trap]) as (vs & tail & _ & Hfill).
    rewrite Hfill in H0. subst es. rewrite focus_values. discriminate.
  - find_focus. intros b j a Hf. injection Hf as <- <- <-.
    repeat split; try assumption. exists [], v, vd. auto.
  - subst les les'. destruct lh as [vs tail | k vs n cont hole tail];
      cbn [lfill]; change (@seq.cat) with (@app) in *; rewrite focus_values; [|discriminate].
    destruct (step_focus _ _ _ _ _ _ _ _ Hstep) as (p & r & t & Hfocus & _).
    rewrite (focus_tail _ tail _ _ _ Hfocus). intros b j a Hf.
    injection Hf as <- -> <-.
    destruct (IHHstep _ _ _ Hfocus) as (-> & -> & Hi & pre & w & d & -> & -> & Hl).
    repeat split; try assumption. exists (v_to_e_list vs ++ pre), w, d.
    now rewrite <- !app_assoc.
Qed.
(* Adapted from Termination.running_step to allow an updated frame. *)
Lemma changing_step goal updated hs s caller inner code next before i after :
  focus code = Some (before, AI_basic i, after) -> straight i ->
  reduce hs s inner code hs s updated next ->
  (forall hs' s' f' es', reduce hs s inner code hs' s' f' es' ->
     hs' = hs /\ s' = s /\ f' = updated /\ es' = next) ->
  finishes goal (running hs s caller updated next) ->
  finishes goal (running hs s caller inner code).
Proof.
  intros Hfocus Hi Hstep Hunique. apply (forced _ (step _)).
  - now apply wrapper_step.
  - intros [[[hs' s'] f'] es'] Hframe.
    destruct (step_focus _ _ _ _ _ _ _ _ Hframe) as (b & r & a & Hf & Hallowed).
    cbn in Hf. injection Hf as <- <- <-. cbn [allowed app] in Hallowed.
    destruct Hallowed as [(-> & inner' & body' & Hlabel & ->) |
      (_ & _ & _ & [[Hc _] | [Hc | (k & hole & vs & jump & Hvs & Hjump & Hc)]])].
    + destruct (step_focus _ _ _ _ _ _ _ _ Hlabel) as (b & r & a & Hf & Hallowed).
      cbn in Hf. injection Hf as <- <- <-. cbn [allowed app] in Hallowed.
      destruct Hallowed as [(code' & Hcode & ->) |
        (_ & _ & _ & [[Hc _] | [Hc | (k & hole & vs & Hvs & Hc)]])].
      * destruct (Hunique _ _ _ _ Hcode) as (-> & -> & -> & ->). reflexivity.
      * exfalso. clear - Hfocus Hc. revert before Hfocus. induction code as [| e code IH]; [discriminate |].
        cbn in Hc. apply andb_prop in Hc as [He Hc]. cbn. rewrite He.
        destruct (focus code) as [[[b r] a] |]; [| discriminate].
        intros before H; injection H as <- -> ->. exact (IH Hc _ eq_refl).
      * subst code. discriminate.
      * exfalso. eapply no_jump; [exact Hfocus | exact Hi | exact Hvs | | exact Hc]. eauto.
    + discriminate.
    + discriminate.
    + exfalso.
      assert (Hnot : is_const jump = false) by (destruct Hjump as [-> | [a ->]]; reflexivity).
      destruct (focus_jump _ hole vs jump Hvs Hnot) as (b & r & a & Hf & Hr).
      rewrite <- Hc in Hf. cbn in Hf. injection Hf as <- <- <-.
      destruct Hr as [<- | (n & es & j & hole' & Hr)].
      * destruct Hjump as [Hj | [a Hj]]; discriminate.
      * injection Hr as _ _ Hcode.
        eapply no_jump; [exact Hfocus | exact Hi | exact Hvs | right; exact Hjump | exact Hcode].
Qed.

Lemma set_code goal hs s caller inner updated vs j w tail :
  f_inst updated = f_inst inner ->
  N.to_nat j < List.length (f_locs inner) ->
  (forall d, f_locs updated = seq.set_nth d (f_locs inner) (N.to_nat j) (word w)) ->
  finishes goal (running hs s caller updated (v_to_e_list vs ++ tail)) ->
  finishes goal (running hs s caller inner
    (v_to_e_list vs ++ i64_value w :: AI_basic (BI_local_set j) :: tail)).
Proof.
  intros Hi Hj Hl. eapply changing_step with (i := BI_local_set j); [|exact I| |].
  - rewrite focus_values. reflexivity.
  - exact (local_set_step (hs,s) inner updated j (word w) (word w) vs tail Hi Hj (Hl _)).
  - intros hs' s' f' es' Hstep.
    assert (Hf : focus (v_to_e_list vs ++ i64_value w :: AI_basic (BI_local_set j) :: tail) =
      Some (v_to_e_list vs ++ [i64_value w], AI_basic (BI_local_set j), tail))
      by (rewrite focus_values; reflexivity).
    destruct (set_focus _ _ _ _ _ _ _ _ Hstep _ _ _ Hf)
      as (-> & -> & Hinst & below & v & d & Hb & -> & Hlocs).
    apply app_inj_tail in Hb as [<- Hv].
    assert (v = word w) by (destruct v as [n|n|r]; [now injection Hv as <-|discriminate|destruct r; discriminate]).
    subst v. specialize (Hl d). destruct f', updated. cbn in *. repeat split; congruence.
Qed.
Definition op b := BI_binop T_i64 (Binop_i b).
Definition lit z := BI_const_num (VAL_int64 (I64.repr z)).
Definition round_code :=
  [BI_local_get 0%N; BI_local_get 1%N; lit 1; op BOI_and; op BOI_mul;
   BI_local_get 0%N; lit 1; op BOI_shl;
   BI_local_get 0%N; lit 63; op (BOI_shr SX_U); lit 27; op BOI_mul;
   op BOI_xor; BI_local_set 0%N;
   BI_local_get 1%N; lit 1; op (BOI_shr SX_U); BI_local_set 1%N].

Definition regs inst x y := Build_frame [word x; word y] inst.

Lemma stack_app vs ws tail :
  v_to_e_list (vs ++ ws) ++ tail = v_to_e_list vs ++ (v_to_e_list ws ++ tail).
Proof. unfold v_to_e_list. rewrite map_app, app_assoc. reflexivity. Qed.

Lemma get_at goal hs s caller inner vs ws j v tail :
  lookup_N (f_locs inner) j = Some v ->
  finishes goal (running hs s caller inner (v_to_e_list vs ++ (v_to_e_list ws ++ v_to_e v :: tail))) ->
  finishes goal (running hs s caller inner (v_to_e_list vs ++ (v_to_e_list ws ++ AI_basic (BI_local_get j) :: tail))).
Proof. rewrite <- !stack_app. apply (local_get_code _ (step _)). Qed.

Lemma bin_at goal hs s caller inner vs ws x y b z tail :
  app_binop (Binop_i b) (VAL_int64 x) (VAL_int64 y) = Some (VAL_int64 z) ->
  finishes goal (running hs s caller inner (v_to_e_list vs ++ (v_to_e_list ws ++ i64_value z :: tail))) ->
  finishes goal (running hs s caller inner (v_to_e_list vs ++ (v_to_e_list ws ++
    i64_value x :: i64_value y :: AI_basic (op b) :: tail))).
Proof. rewrite <- !stack_app. apply (binop_i64_code _ (step _)). Qed.

Lemma round_run goal hs s caller inst vs x y tail :
  finishes goal (running hs s caller (regs inst (advance_x x) (advance_y y))
    (v_to_e_list vs ++ i64_value (term x y) :: tail)) ->
  finishes goal (running hs s caller (regs inst x y)
    (v_to_e_list vs ++ (to_e_list round_code ++ tail))).
Proof.
  intro H.

  pose (t := word (term x y)).
  pose (l := I64.shl x I64.one).
  pose (h := I64.shru x (I64.repr 63)).
  pose (r := I64.mul h (I64.repr 27)).
  apply (get_at _ hs s caller _ vs [] 0%N (word x)); [reflexivity|].
  apply (get_at _ hs s caller _ vs [word x] 1%N (word y)); [reflexivity|].
  apply (bin_at _ hs s caller _ vs [word x] y I64.one BOI_and (I64.and y I64.one)); [reflexivity|].
  apply (bin_at _ hs s caller _ vs [] x (I64.and y I64.one) BOI_mul (term x y)); [reflexivity|].
  apply (get_at _ hs s caller _ vs [t] 0%N (word x)); [reflexivity|].
  apply (bin_at _ hs s caller _ vs [t] x I64.one BOI_shl l); [reflexivity|].
  apply (get_at _ hs s caller _ vs [t; word l] 0%N (word x)); [reflexivity|].
  apply (bin_at _ hs s caller _ vs [t; word l] x (I64.repr 63) (BOI_shr SX_U) h); [reflexivity|].
  apply (bin_at _ hs s caller _ vs [t; word l] h (I64.repr 27) BOI_mul r); [reflexivity|].
  apply (bin_at _ hs s caller _ vs [t] l r BOI_xor (advance_x x)); [reflexivity|].
  rewrite <- stack_app.
  apply (set_code _ hs s caller _ (regs inst (advance_x x) y) (vs ++ [t]) 0%N (advance_x x));
    [reflexivity|cbn; lia|reflexivity|].
  apply (local_get_code _ (step _) hs s caller _ (vs ++ [t]) 1%N (word y)); [reflexivity|].
  apply (binop_i64_code _ (step _) hs s caller _ (vs ++ [t]) y I64.one (BOI_shr SX_U) (advance_y y));
    [reflexivity|].
  apply (set_code _ hs s caller _ (regs inst (advance_x x) (advance_y y))
    (vs ++ [t]) 1%N (advance_y y)); [reflexivity|cbn; lia|reflexivity|].
  rewrite stack_app. exact H.
Qed.

(* Each round leaves a summand below the recursive result. The trailing
   XORs combine them in the same order as Contract.accumulate. *)
Fixpoint rounds n :=
  match n with
  | O => [lit 0]
  | S k => round_code ++ rounds k ++ [op BOI_xor]
  end.

Lemma rounds_run goal hs s caller inst n vs x y tail :
  (forall f, finishes goal (running hs s caller f
    (v_to_e_list vs ++ i64_value (result n x y) :: tail))) ->
  finishes goal (running hs s caller (regs inst x y)
    (v_to_e_list vs ++ (to_e_list (rounds n) ++ tail))).
Proof.
  revert vs x y tail. induction n as [|n IH]; intros vs x y tail H.
  - apply H.
  - cbn [rounds]. unfold to_e_list. rewrite !map_app, <- !app_assoc.
    apply round_run.
    change (finishes goal (running hs s caller (regs inst (advance_x x) (advance_y y))
      (v_to_e_list vs ++ (v_to_e_list [word (term x y)] ++
        (to_e_list (rounds n) ++ AI_basic (op BOI_xor) :: tail))))).
    rewrite <- stack_app. apply IH. intro f. rewrite stack_app.
    apply (binop_i64_code _ (step _) hs s caller f vs (term x y)
      (result n (advance_x x) (advance_y y)) BOI_xor (result (S n) x y) tail);
      [reflexivity|apply H].
Qed.
Definition mul_function := Build_module_func 0%N [] (rounds 64).

Lemma mul_finishes hs s caller a inst x y :
  lookup_N (s_funcs s) a = Some (FC_func_native signature inst mul_function) ->
  finishes (hs, s, caller, v_to_e_list [word (product x y)])
           (hs, s, caller, v_to_e_list [word x; word y] ++ [AI_invoke a]).
Proof.
  intro Ha.
  eapply (native_call _ (step _)) with (args := [word x; word y]) (defaults := []);
    [exact Ha | reflexivity | reflexivity |].
  rewrite <- (app_nil_r (to_e_list (rounds 64))).
  apply (rounds_run _ hs s caller inst 64 [] x y []). intro f.
  assert (E : result 64 x y = product x y).
  { change (result 64 x y = I64.repr (accumulate 64 (u x) (u y))). rewrite <- (result_exact 64 x y). symmetry. apply I64.repr_unsigned. }
  rewrite E. apply (returned _ (step _)). apply done.
Qed.

(* The square export has one argument. Copy it into the second local and
   run the multiplication rounds, which compute product x x. *)
Definition square_code := BI_local_get 0%N :: BI_local_set 1%N :: rounds 64.
Definition square_function := Build_module_func 1%N [T_num T_i64] square_code.

Lemma square_finishes hs s caller a inst x :
  lookup_N (s_funcs s) a = Some (FC_func_native square_signature inst square_function) ->
  finishes (hs, s, caller, v_to_e_list [word (product x x)])
           (hs, s, caller, v_to_e_list [word x] ++ [AI_invoke a]).
Proof.
  intro Ha.
  eapply (native_call _ (step _)) with (args := [word x])
    (defaults := [VAL_num (bitzero T_i64)]);
    [exact Ha | reflexivity | reflexivity |].
  change (to_e_list square_code) with
    (AI_basic (BI_local_get 0%N) :: AI_basic (BI_local_set 1%N) :: to_e_list (rounds 64)).
  apply (local_get_code _ (step _) hs s caller _ [] 0%N (word x)); [reflexivity |].
  apply (set_code _ hs s caller _ (regs inst x x) [] 1%N x);
    [reflexivity | cbn; lia | reflexivity |].
  rewrite <- (app_nil_r (to_e_list (rounds 64))).
  apply (rounds_run _ hs s caller inst 64 [] x x []). intro f.
  assert (E : result 64 x x = product x x).
  { change (result 64 x x = I64.repr (accumulate 64 (u x) (u x))).
    rewrite <- (result_exact 64 x x). symmetry. apply I64.repr_unsigned. }
  rewrite E. apply (returned _ (step _)). apply done.
Qed.
End Multiplication.

Definition k_module := Build_module [signature; square_signature]
  [add_function; mul_function; square_function] [] [] [] [] [] None []
  [Build_module_export (list_byte_of_string "k_add") (MED_func 0%N);
   Build_module_export (list_byte_of_string "k_mul") (MED_func 1%N);
   Build_module_export (list_byte_of_string "k_square") (MED_func 2%N)].

Lemma module_parses : run_parse_module k_bytes = Some k_module.
Proof. vm_compute. reflexivity. Qed.

Theorem add_accepted : FieldKContract.add k_bytes.
Proof.
  exists k_module. split; [exact module_parses |]. split.
  - repeat split. exists 0%N, add_function. repeat split. now left.
  - intros hfc memory runtime. split.
    + pose (inst := Build_moduleinst [signature; square_signature] [0%N; 1%N; 2%N] [] [] [] [] [] []).
      exists (Build_store_record [FC_func_native signature inst add_function;
        FC_func_native signature inst mul_function;
        FC_func_native square_signature inst square_function] [] [] [] [] []), inst, 0%N.
      split; [reflexivity |]. split.
      * constructor; [exists signature; now split |].
        constructor; [exists signature; now split |].
        constructor; [exists square_signature; now split | constructor].
      * exists 0%N. split; [now left | reflexivity].
    + intros s inst a Hlinked hs caller x y. apply (add_finishes hs s caller a inst).
      apply (linked_function _ _ _ _ _ 0%N _ Hlinked); [| reflexivity | reflexivity].
      intros i [H | [H | [H | []]]]; [now injection H as <- | discriminate | discriminate].
Qed.

Theorem mul_accepted : FieldKContract.mul k_bytes.
Proof.
  exists k_module. split; [exact module_parses |]. split.
  - repeat split. exists 1%N, mul_function. repeat split. now right; left.
  - intros hfc memory runtime. split.
    + pose (inst := Build_moduleinst [signature; square_signature] [0%N; 1%N; 2%N] [] [] [] [] [] []).
      exists (Build_store_record [FC_func_native signature inst add_function;
        FC_func_native signature inst mul_function;
        FC_func_native square_signature inst square_function] [] [] [] [] []), inst, 1%N.
      split; [reflexivity |]. split.
      * constructor; [exists signature; now split |].
        constructor; [exists signature; now split |].
        constructor; [exists square_signature; now split | constructor].
      * exists 1%N. split; [now right; left | reflexivity].
    + intros s inst a Hlinked hs caller x y. apply (mul_finishes hs s caller a inst).
      apply (linked_function _ _ _ _ _ 1%N _ Hlinked); [| reflexivity | reflexivity].
      intros i [H | [H | [H | []]]]; [discriminate | now injection H as <- | discriminate].
Qed.

Theorem square_accepted : FieldKContract.square k_bytes.
Proof.
  exists k_module. split; [exact module_parses |]. split.
  - repeat split. exists 2%N, square_function. repeat split. now right; right; left.
  - intros hfc memory runtime. split.
    + pose (inst := Build_moduleinst [signature; square_signature] [0%N; 1%N; 2%N] [] [] [] [] [] []).
      exists (Build_store_record [FC_func_native signature inst add_function;
        FC_func_native signature inst mul_function;
        FC_func_native square_signature inst square_function] [] [] [] [] []), inst, 2%N.
      split; [reflexivity |]. split.
      * constructor; [exists signature; now split |].
        constructor; [exists signature; now split |].
        constructor; [exists square_signature; now split | constructor].
      * exists 2%N. split; [now right; right; left | reflexivity].
    + intros s inst a Hlinked hs caller x. apply (square_finishes hs s caller a inst).
      apply (linked_at _ _ _ _ _ _ 2%N _ Hlinked); [| reflexivity | reflexivity].
      intros i [H | [H | [H | []]]]; [discriminate | discriminate | now injection H as <-].
Qed.
