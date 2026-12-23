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

From PQAI Require Import KAlgebra KInverse KCalls.

Section Multiplication.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.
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


(* Reuse the same round proof at top level and under k_inv. *)
Section Body.
Variable hs : host_state.
Variable s : store_record.
Variable K : frame -> list administrative_instruction -> Prop.
Hypothesis progress_code : progresses hs s K.

Lemma get_at inner vs ws j v tail :
  lookup_N (f_locs inner) j = Some v ->
  K inner (v_to_e_list vs ++ (v_to_e_list ws ++ v_to_e v :: tail)) ->
  K inner (v_to_e_list vs ++ (v_to_e_list ws ++ AI_basic (BI_local_get j) :: tail)).
Proof. rewrite <- !stack_app. apply (get_step hs s K progress_code). Qed.

Lemma bin_at inner vs ws x y b z tail :
  app_binop (Binop_i b) (VAL_int64 x) (VAL_int64 y) = Some (VAL_int64 z) ->
  K inner (v_to_e_list vs ++ (v_to_e_list ws ++ i64_value z :: tail)) ->
  K inner (v_to_e_list vs ++ (v_to_e_list ws ++
    i64_value x :: i64_value y :: AI_basic (op b) :: tail)).
Proof. rewrite <- !stack_app. apply (bin_step hs s K progress_code). Qed.

Lemma round_run inst vs x y tail :
  K (regs inst (advance_x x) (advance_y y))
    (v_to_e_list vs ++ i64_value (term x y) :: tail) ->
  K (regs inst x y)
    (v_to_e_list vs ++ (to_e_list round_code ++ tail)).
Proof.
  intro H.

  pose (t := word (term x y)).
  pose (l := I64.shl x I64.one).
  pose (h := I64.shru x (I64.repr 63)).
  pose (r := I64.mul h (I64.repr 27)).
  apply (get_at _ vs [] 0%N (word x)); [reflexivity|].
  apply (get_at _ vs [word x] 1%N (word y)); [reflexivity|].
  apply (bin_at _ vs [word x] y I64.one BOI_and (I64.and y I64.one)); [reflexivity|].
  apply (bin_at _ vs [] x (I64.and y I64.one) BOI_mul (term x y)); [reflexivity|].
  apply (get_at _ vs [t] 0%N (word x)); [reflexivity|].
  apply (bin_at _ vs [t] x I64.one BOI_shl l); [reflexivity|].
  apply (get_at _ vs [t; word l] 0%N (word x)); [reflexivity|].
  apply (bin_at _ vs [t; word l] x (I64.repr 63) (BOI_shr SX_U) h); [reflexivity|].
  apply (bin_at _ vs [t; word l] h (I64.repr 27) BOI_mul r); [reflexivity|].
  apply (bin_at _ vs [t] l r BOI_xor (advance_x x)); [reflexivity|].
  rewrite <- stack_app.
  apply (set_step hs s K progress_code _ (regs inst (advance_x x) y) (vs ++ [t]) 0%N (advance_x x));
    [reflexivity|cbn; lia|reflexivity|].
  apply (get_step hs s K progress_code _ (vs ++ [t]) 1%N (word y)); [reflexivity|].
  apply (bin_step hs s K progress_code _ (vs ++ [t]) y I64.one (BOI_shr SX_U) (advance_y y));
    [reflexivity|].
  apply (set_step hs s K progress_code _ (regs inst (advance_x x) (advance_y y))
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

Lemma rounds_run inst n vs x y tail :
  (forall f, K f
    (v_to_e_list vs ++ i64_value (result n x y) :: tail)) ->
  K (regs inst x y)
    (v_to_e_list vs ++ (to_e_list (rounds n) ++ tail)).
Proof.
  revert vs x y tail. induction n as [|n IH]; intros vs x y tail H.
  - apply H.
  - cbn [rounds]. unfold to_e_list. rewrite !map_app, <- !app_assoc.
    apply round_run.
    change (K (regs inst (advance_x x) (advance_y y))
      (v_to_e_list vs ++ (v_to_e_list [word (term x y)] ++
        (to_e_list (rounds n) ++ AI_basic (op BOI_xor) :: tail)))).
    rewrite <- stack_app. apply IH. intro f. rewrite stack_app.
    apply (bin_step hs s K progress_code f vs (term x y)
      (result n (advance_x x) (advance_y y)) BOI_xor (result (S n) x y) tail);
      [reflexivity|apply H].
Qed.
End Body.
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
  apply (rounds_run hs s _ (outer_progress _ hs s caller) inst 64 [] x y []). intro f.
  rewrite <- product_result. apply (returned _ (step _)). apply done.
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
  apply (set_step hs s _ (outer_progress _ hs s caller) _ (regs inst x x) [] 1%N x);
    [reflexivity | cbn; lia | reflexivity |].
  rewrite <- (app_nil_r (to_e_list (rounds 64))).
  apply (rounds_run hs s _ (outer_progress _ hs s caller) inst 64 [] x x []). intro f.
  rewrite <- product_result. apply (returned _ (step _)). apply done.
Qed.

(* The same addition chain as leanVM K::inv. Each join consumes one
   stack word, squares it n times and multiplies by the saved word j. *)
Fixpoint squares_code (n : nat) tail :=
  match n with
  | O => tail
  | S k => BI_call 2%N :: squares_code k tail
  end.
Definition join_code n j tail :=
  squares_code n (BI_local_get j :: BI_call 1%N :: tail).
Definition save j tail := BI_local_set j :: BI_local_get j :: tail.
Definition inv_code :=
  BI_local_get 0%N ::
  join_code 1 0%N (join_code 1 0%N (
  save 1%N (join_code 3 1%N (
  save 0%N (join_code 6 0%N (
  save 2%N (join_code 12 2%N (
  save 0%N (join_code 24 0%N (
  join_code 12 2%N (join_code 3 1%N [BI_call 2%N]))))))))))).
Definition inv_function := Build_module_func 1%N [T_num T_i64; T_num T_i64] inv_code.

Section Inversion.
Variable hs : host_state.
Variable s : store_record.
Variable caller : frame.
Variable inst : moduleinst.
Variable x : I64.int.
Variables am asq : funcaddr.
Hypothesis M : lookup_N (inst_funcs inst) 1%N = Some am.
Hypothesis Sqr : lookup_N (inst_funcs inst) 2%N = Some asq.
Hypothesis MF : lookup_N (s_funcs s) am = Some (FC_func_native signature inst mul_function).
Hypothesis SF : lookup_N (s_funcs s) asq = Some (FC_func_native unary_signature inst square_function).
Local Abbreviation outer locals := (Build_frame locals inst).

Lemma multiply_inside goal locals a b tail :
  finishes goal (running hs s caller (outer locals) (i64_value (product a b) :: tail)) ->
  finishes goal (running hs s caller (outer locals)
    (v_to_e_list [word a;word b] ++ AI_basic (BI_call 1%N) :: tail)).
Proof.
  intro H. eapply begin_call with (args := [word a;word b]) (defaults := []);
    [exact M|exact MF|reflexivity|reflexivity|].
  rewrite <- (app_nil_r (to_e_list (rounds 64))).
  apply (rounds_run hs s _ (nested_progress goal hs s caller (outer locals) 1 tail)
    inst 64 [] a b []). intro f.
  rewrite <- product_result. apply (resume _ _ _ _ _ f [word (product a b)]); [reflexivity|exact H].
Qed.

Lemma square_inside goal locals a tail :
  finishes goal (running hs s caller (outer locals) (i64_value (sq a) :: tail)) ->
  finishes goal (running hs s caller (outer locals)
    (v_to_e_list [word a] ++ AI_basic (BI_call 2%N) :: tail)).
Proof.
  intro H. eapply begin_call with (args := [word a]) (defaults := [word I64.zero]);
    [exact Sqr|exact SF|reflexivity|reflexivity|].
  pose proof (nested_progress goal hs s caller (outer locals) 1 tail) as P.
  change (to_e_list square_code) with
    (AI_basic (BI_local_get 0%N) :: AI_basic (BI_local_set 1%N) :: to_e_list (rounds 64)).
  apply (get_step hs s _ P _ [] 0%N (word a)); [reflexivity|].
  apply (set_step hs s _ P _ (regs inst a a) [] 1%N a); [reflexivity|cbn;lia|reflexivity|].
  rewrite <- (app_nil_r (to_e_list (rounds 64))).
  apply (rounds_run hs s _ P inst 64 [] a a []). intro f.
  rewrite <- product_result. apply (resume _ _ _ _ _ f [word (sq a)]); [reflexivity|exact H].
Qed.

Lemma squares_run goal locals n a tail :
  finishes goal (running hs s caller (outer locals) (i64_value (frob n a) :: to_e_list tail)) ->
  finishes goal (running hs s caller (outer locals)
    (i64_value a :: to_e_list (squares_code n tail))).
Proof.
  revert a. induction n as [|n IH]; intros a H; [exact H|].
  apply (square_inside _ locals a (to_e_list (squares_code n tail))). apply IH. exact H.
Qed.

(* Indices m and n count steps of the original recurrence, so the two
   inputs are t(m+1) and t(n+1). The result is t(m+n+2). *)
Lemma join_run goal locals m n j tail :
  lookup_N locals j = Some (word (chain n x x)) ->
  finishes goal (running hs s caller (outer locals)
    (i64_value (chain (m + S n) x x) :: to_e_list tail)) ->
  finishes goal (running hs s caller (outer locals)
    (i64_value (chain m x x) :: to_e_list (join_code (S n) j tail))).
Proof.
  intros L H. unfold join_code. apply squares_run.
  apply (local_get_code _ (step _) hs s caller (outer locals)
    [word (frob (S n) (chain m x x))] j (word (chain n x x))); [exact L|].
  apply (multiply_inside _ locals (frob (S n) (chain m x x)) (chain n x x) (to_e_list tail)).
  rewrite join_powers. exact H.
Qed.

Lemma save_run goal locals updated j a tail :
  N.to_nat j < List.length locals ->
  (forall d, updated = seq.set_nth d locals (N.to_nat j) (word a)) ->
  lookup_N updated j = Some (word a) ->
  finishes goal (running hs s caller (outer updated) (i64_value a :: to_e_list tail)) ->
  finishes goal (running hs s caller (outer locals) (i64_value a :: to_e_list (save j tail))).
Proof.
  intros B U L H.
  apply (set_step hs s _ (outer_progress _ hs s caller) _ (outer updated) [] j a);
    [reflexivity|exact B|exact U|].
  apply (local_get_code _ (step _) hs s caller (outer updated) [] j (word a)); assumption.
Qed.

Lemma inv_finishes addr :
  lookup_N (s_funcs s) addr = Some (FC_func_native unary_signature inst inv_function) ->
  finishes (hs,s,caller,v_to_e_list [word (inverse x)])
    (hs,s,caller,v_to_e_list [word x] ++ [AI_invoke addr]).
Proof.
  intro A. eapply (native_call _ (step _)) with (args := [word x])
    (defaults := [word I64.zero; word I64.zero]); [exact A|reflexivity|reflexivity|].
  apply (local_get_code _ (step _) hs s caller _ [] 0%N (word x)); [reflexivity|].
  apply (join_run _ _ 0 0 0%N); [reflexivity|].
  apply (join_run _ _ 1 0 0%N); [reflexivity|].
  pose (t3 := word (chain 2 x x)).
  apply (save_run _ _ [word x;t3;word I64.zero] 1%N); [cbn;lia|reflexivity|reflexivity|].
  apply (join_run _ _ 2 2 1%N); [reflexivity|].
  pose (t6 := word (chain 5 x x)).
  apply (save_run _ _ [t6;t3;word I64.zero] 0%N); [cbn;lia|reflexivity|reflexivity|].
  apply (join_run _ _ 5 5 0%N); [reflexivity|].
  pose (t12 := word (chain 11 x x)).
  apply (save_run _ _ [t6;t3;t12] 2%N); [cbn;lia|reflexivity|reflexivity|].
  apply (join_run _ _ 11 11 2%N); [reflexivity|].
  pose (t24 := word (chain 23 x x)).
  apply (save_run _ _ [t24;t3;t12] 0%N); [cbn;lia|reflexivity|reflexivity|].
  apply (join_run _ _ 23 23 0%N); [reflexivity|].
  apply (join_run _ _ 47 11 2%N); [reflexivity|].
  apply (join_run _ _ 59 2 1%N); [reflexivity|].
  apply (square_inside _ _ (chain 62 x x) []).
  apply (returned _ (step _) hs s caller _ (word (inverse x))). apply done.
Qed.
End Inversion.
End Multiplication.

Definition k_module := Build_module [signature; square_signature]
  [add_function; mul_function; square_function; inv_function] [] [] [] [] [] None []
  [Build_module_export (list_byte_of_string "k_add") (MED_func 0%N);
   Build_module_export (list_byte_of_string "k_mul") (MED_func 1%N);
   Build_module_export (list_byte_of_string "k_square") (MED_func 2%N);
   Build_module_export (list_byte_of_string "k_inv") (MED_func 3%N)].

Lemma module_parses : run_parse_module k_bytes = Some k_module.
Proof. vm_compute. reflexivity. Qed.

Section Linking.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}.

Lemma witness_link label index :
  exported_as label k_module index ->
  lookup_N [0%N;1%N;2%N;3%N] index = Some index ->
  exists s inst a, @linked hfc memory label k_module s inst a.
Proof.
  intros Ex At.
  pose (inst := Build_moduleinst [signature; square_signature] [0%N;1%N;2%N;3%N] [] [] [] [] [] []).
  exists (Build_store_record [FC_func_native signature inst add_function;
    FC_func_native signature inst mul_function;
    FC_func_native unary_signature inst square_function;
    FC_func_native unary_signature inst inv_function] [] [] [] [] []), inst, index.
  split; [reflexivity|]. split.
  - constructor; [exists signature; now split |].
    constructor; [exists signature; now split |].
    constructor; [exists unary_signature; now split |].
    constructor; [exists unary_signature; now split | constructor].
  - exists index. now split.
Qed.

Lemma providers s inst addr :
  @linked hfc memory "k_inv" k_module s inst addr ->
  exists am asq,
    lookup_N (inst_funcs inst) 1%N = Some am /\
    lookup_N (inst_funcs inst) 2%N = Some asq /\
    lookup_N (s_funcs s) am = Some (FC_func_native signature inst mul_function) /\
    lookup_N (s_funcs s) asq = Some (FC_func_native unary_signature inst square_function).
Proof.
  intros (_ & H & _).
  inversion H as [|? ? ? ? ? H1]; subst.
  inversion H1 as [|? am ? ? F H2]; subst.
  inversion H2 as [|? asq ? ? G H3]; subst.
  destruct F as (t & T & F), G as (u & U & G).
  change (Some signature = Some t) in T. injection T as <-.
  change (Some unary_signature = Some u) in U. injection U as <-.
  exists am, asq. repeat split; try assumption; congruence.
Qed.
End Linking.

Ltac unique_export :=
  intros i [H | [H | [H | [H | []]]]]; try discriminate; now injection H as <-.

Theorem add_accepted : FieldKContract.add k_bytes.
Proof.
  exists k_module. split; [exact module_parses |]. split.
  - repeat split. exists 0%N, add_function. repeat split. now left.
  - intros hfc memory runtime. split.
    + apply (witness_link _ 0%N); [unfold exported_as; cbn [k_module mod_exports In]; auto|reflexivity].
    + intros s inst a Hlinked hs caller x y. apply (add_finishes hs s caller a inst).
      apply (linked_at _ _ _ _ _ _ 0%N _ Hlinked); [| reflexivity | reflexivity].
      unique_export.
Qed.

Theorem mul_accepted : FieldKContract.mul k_bytes.
Proof.
  exists k_module. split; [exact module_parses |]. split.
  - repeat split. exists 1%N, mul_function. repeat split. now right; left.
  - intros hfc memory runtime. split.
    + apply (witness_link _ 1%N); [unfold exported_as; cbn [k_module mod_exports In]; auto|reflexivity].
    + intros s inst a Hlinked hs caller x y. apply (mul_finishes hs s caller a inst).
      apply (linked_at _ _ _ _ _ _ 1%N _ Hlinked); [| reflexivity | reflexivity].
      unique_export.
Qed.

Theorem square_accepted : FieldKContract.square k_bytes.
Proof.
  exists k_module. split; [exact module_parses |]. split.
  - repeat split. exists 2%N, square_function. repeat split. now right; right; left.
  - intros hfc memory runtime. split.
    + apply (witness_link _ 2%N); [unfold exported_as; cbn [k_module mod_exports In]; auto|reflexivity].
    + intros s inst a Hlinked hs caller x. apply (square_finishes hs s caller a inst).
      apply (linked_at _ _ _ _ _ _ 2%N _ Hlinked); [| reflexivity | reflexivity].
      unique_export.
Qed.

Theorem inv_accepted : FieldKContract.inv k_bytes.
Proof.
  exists k_module. split; [exact module_parses |]. split.
  - repeat split. exists 3%N, inv_function. repeat split. now right; right; right; left.
  - intros hfc memory runtime. split.
    + apply (witness_link _ 3%N); [now right; right; right; left|reflexivity].
    + intro x. exists (inverse x). split; [apply inverse_correct|].
      intros s inst a Hlinked hs caller.
      destruct (providers _ _ _ Hlinked) as (am & asq & M & Sqr & MF & SF).
      apply (inv_finishes hs s caller inst x am asq M Sqr MF SF a).
      apply (linked_at _ _ _ _ _ _ 3%N _ Hlinked); [unique_export|reflexivity|reflexivity].
Qed.
