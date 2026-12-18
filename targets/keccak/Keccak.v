From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From PQAI Require Import Steps Determinacy Termination ArtifactBytes.
From Specs Require Import KeccakContract.
Import ListNotations.
Local Open Scope list_scope.
From PQAI Require Import KeccakSteps KeccakGuards KeccakMemory.
From PQAI Require Import KeccakOps.
From PQAI Require Import KeccakRound.
From PQAI Require Import KeccakIO.

Definition guard error test :=
  BI_const_num (VAL_int32 (I32.repr error)) ::
    (compile test ++ [BI_br_if 0%N; BI_drop]).

Definition body :=
  loads indices ++ calls rc ++ sets 6 25 ++ stores 0 25 ++
  [BI_const_num (VAL_int32 (I32.repr 200))].
Definition entry_function :=
  Build_module_func 0%N (i64s 25) (guard (-2) (zero valid) ++ guard (-1) short ++ body).
Definition keccak_module :=
  Build_module [signature;round_signature] [entry_function;round_function]
    [] [] [] [] [] None [memory_import]
    [Build_module_export (list_byte_of_string "keccak_permute") (MED_func 0%N)].

(* Signed LEB128 constants and the unsigned words of the specification
   represent the same bit patterns, including the high-bit round constants. *)
Lemma signed_calls cs :
  calls (List.map (fun z => I64.signed (I64.repr z)) cs) = calls cs.
Proof.
  induction cs as [|z cs IH]; [reflexivity|].
  cbn [List.map calls literal]. unfold literal. now rewrite I64.repr_signed, IH.
Qed.
Lemma module_parses : run_parse_module keccak_bytes = Some keccak_module.
Proof.
  unfold keccak_module, entry_function, body. rewrite <- (signed_calls rc).
  vm_compute. reflexivity.
Qed.

Lemma state_length cs a : List.length a = 25 -> List.length (fold_left round cs a) = 25.
Proof.
  revert a. induction cs as [|z cs IH]; intros a L; [exact L|].
  apply IH, round_length.
Qed.
Lemma encode_length xs : List.length (encode xs) = 8 * List.length xs.
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  change (List.length (limb_bytes x ++ encode xs) = 8 * S (List.length xs)).
  rewrite length_app, IH. change (List.length (limb_bytes x)) with 8. lia.
Qed.
Section Entry.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Lemma body_run (goal : state -> Prop) hs s caller inst addr ma m p l q n r k :
  lookup_N (inst_funcs inst) 1%N = Some addr ->
  lookup_N (s_funcs s) addr = Some (FC_func_native round_signature inst round_function) ->
  inst_mems inst = [ma] -> lookup_N (s_mems s) ma = Some m ->
  (offset p + 200 <= mem_length m)%N ->
  (offset q + 200 <= mem_length m)%N ->
  (forall t, written ma p q s t -> goal (hs,t,caller,[i32_value (I32.repr 200)])) ->
  finishes goal (running hs s caller
    (Build_frame ([word p;word l;word q;word n;word r;word k] ++ repeat (val I64.zero) 25) inst)
    (to_e_list body)).
Proof.
  intros A F Mi Ms BP BQ H.
  destruct (slice_exists m (offset p) 200 BP) as (bs & L & S).
  pose (args := [word p;word l;word q;word n;word r;word k]).
  pose (inner := Build_frame (args ++ repeat (val I64.zero) 25) inst).
  unfold body. rewrite !code_app.
  apply (loads_run goal hs s caller inner p m bs indices []);
    [reflexivity|unfold smem; change (f_inst inner) with inst; rewrite Mi; exact Ms|
     exact BP|exact L|exact S|intros i J; apply in_seq in J; lia|].
  assert (D : List.length (decode bs) = 25) by (unfold decode; rewrite length_map; reflexivity).
  apply (calls_run goal hs s caller inner addr inst (decode bs) rc); [exact A|exact F|exact D|].
  pose (xs := fold_left round rc (decode bs)).
  assert (X : List.length xs = 25) by (apply state_length; exact D).
  pose proof (install hs s _ (outer_progress goal hs s caller) inst args (repeat (val I64.zero) 25)
    [] [] xs) as P.
  assert (Xi : @List.length i64 xs = 25) by exact X.
  rewrite Xi, !app_nil_r in P. apply P; [reflexivity|].
  pose (out := Build_frame (args ++ List.map val xs) inst).
  pose proof (stores_run goal hs caller out ma q xs
    [i32_value (I32.repr 200)] eq_refl Mi s m args 0 Ms eq_refl eq_refl) as W.
  first [rewrite X in W|rewrite Xi in W]. apply W; [exact BQ|].
  intros t mt U M T E Y O.
  apply (returned _ (step _) hs t caller out (word (I32.repr 200))).
  intro Stop. apply done; [apply H|exact Stop].
  destruct U as (U1 & U2 & U3 & U4 & U5 & U6 & U7).
  unfold written. repeat split; try assumption.
  exists m,mt,bs. repeat split; try assumption.
  - exact (slice_read _ _ _ _ L S).
  - rewrite N.add_0_r in Y. apply slice_read; [|exact Y].
    change (List.length (encode xs) = 200). rewrite encode_length; first [rewrite X|rewrite Xi]. reflexivity.
  - intros i R. apply O. unfold offset. pose proof (I32.unsigned_range q). lia.
Qed.
End Entry.
Section Run.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.
Lemma guard_run (goal : state -> Prop) hs s caller inner extra args error test tail (P Q : Prop) :
  f_locs inner = List.map word args ++ extra ->
  scoped (List.length args) test ->
  ((eval args test = I32.one /\ P) \/ (eval args test = I32.zero /\ Q)) ->
  (P -> goal (hs,s,caller,[i32_value (I32.repr error)])) ->
  (Q -> finishes goal (running hs s caller inner (to_e_list tail))) ->
  finishes goal (running hs s caller inner (to_e_list (guard error test ++ tail))).
Proof.
  intros Loc Sc D Bad Good.
  unfold guard, to_e_list. cbn [app List.map]. rewrite <- app_assoc. change (@seq.map) with (@List.map). cbn [List.map]. rewrite map_app.
  apply (eval_code _ hs s caller inner extra args test [word (I32.repr error)]);
    [exact Loc|exact Sc|].
  destruct D as [[E H]|[E H]]; rewrite E.
  - apply (branch_code _ hs s caller inner (I32.repr error) true).
    apply branch_result. now apply Bad.
  - apply (branch_code _ hs s caller inner (I32.repr error) false).
    apply drop_code. now apply Good.
Qed.

Lemma permute_run hs s caller a addr inst ma m p l q n r k :
  lookup_N (s_funcs s) a = Some (FC_func_native signature inst entry_function) ->
  lookup_N (inst_funcs inst) 1%N = Some addr ->
  lookup_N (s_funcs s) addr = Some (FC_func_native round_signature inst round_function) ->
  inst_mems inst = [ma] -> lookup_N (s_mems s) ma = Some m ->
  mem_length m = (2^32)%N ->
  finishes
    (fun final => exists t result,
      final = (hs, t, caller, v_to_e_list [word result]) /\
      outcome ma p l q n r k s t result)
    (hs,s,caller,v_to_e_list [word p;word l;word q;word n;word r;word k] ++ [AI_invoke a]).
Proof.
  intros Ha A F Mi Ms Ml.
  eapply (native_call _ (step _)) with
    (args := [word p;word l;word q;word n;word r;word k]) (defaults := repeat (val I64.zero) 25);
    [exact Ha|reflexivity|reflexivity|].
  apply (guard_run _ hs s caller _ (repeat (val I64.zero) 25) [p;l;q;n;r;k] (-2) (zero valid) _
     (~ regions p l q n r k) (regions p l q n r k)).
  - reflexivity.
  - vm_compute. repeat split; lia.
  - change ((KeccakGuards.calc Eq (eval [p;l;q;n;r;k] valid) I32.zero = I32.one /\ ~ regions p l q n r k) \/
           (KeccakGuards.calc Eq (eval [p;l;q;n;r;k] valid) I32.zero = I32.zero /\ regions p l q n r k)).
    destruct (valid_ok p l q n r k) as [[E V]|[E V]]; rewrite E; [right|left]; now split.
  - intro H. exists s,(I32.repr (-2)). split; [reflexivity|]. left. auto.
  - intro V.
    apply (guard_run _ hs s caller _ (repeat (val I64.zero) 25) [p;l;q;n;r;k] (-1) short _
      (I32.unsigned n < 200)%Z (200 <= I32.unsigned n)%Z).
    + reflexivity.
    + vm_compute. repeat split; lia.
    + destruct (less n (I32.repr 200)) as [[E H]|[E H]];
        change (I32.unsigned (I32.repr 200)) with 200%Z in H;
        [left|right]; split; try exact E; lia.
    + intro H. exists s,(I32.repr (-1)). split; [reflexivity|]. right; left. auto.
    + intro H. apply (body_run _ hs s caller inst addr ma m p l q n r k);
        [exact A|exact F|exact Mi|exact Ms| | |].
      * destruct V as (L & [_ P] & _). unfold offset. rewrite Ml. lia.
      * destruct V as (_ & _ & [_ Q] & _). unfold offset. rewrite Ml. lia.
      * intros t W. exists t,(I32.repr 200). split; [reflexivity|].
        right; right. auto.
Qed.
End Run.

Theorem permute_accepted : KeccakContract.permute keccak_bytes.
Proof.
  exists keccak_module. split; [exact module_parses|]. split.
  - repeat split. exists 0%N, entry_function. repeat split. now left.
  - intros hfc memory runtime. split.
    + pose (inst := Build_moduleinst [signature;round_signature] [0%N;1%N] [] [0%N] [] [] [] []).
      pose (m := Build_meminst limits4G (mem_make (2^32)%N)).
      exists (Build_store_record [FC_func_native signature inst entry_function;
                FC_func_native round_signature inst round_function] [] [m] [] [] []),
        inst, 0%N, 0%N.
      split; [reflexivity|]. split.
      * constructor; [exists signature; now split|].
        constructor; [exists round_signature; now split|constructor].
      * split; [reflexivity|]. split.
        -- exists m. split; [reflexivity|]. split; [reflexivity|].
           exact (mem_make_length (2^32)%N).
        -- exists 0%N. split; [now left|reflexivity].
    + intros s inst a ma (_ & Func & Mi & (m & Ms & _ & Ml) & i & Export & Addr)
        hs caller p l q n r k.
      destruct Export as [E|[]]. injection E as <-.
      destruct (inst_funcs inst) as [|entry more] eqn:Eq2; [inversion Func|].
      inversion Func as [| fn addr rest other Entry Rest]; subst.
      destruct more as [|b more]; [inversion Rest|].
      inversion Rest as [| fn' helper rest' other' Round Rest']; subst.
      destruct Entry as (ty & Ty & Fn). cbn in Ty. injection Ty as <-.
      destruct Round as (ty & Ty & R). cbn in Ty. injection Ty as <-.
      cbn in Addr. injection Addr as ->.
      eapply permute_run; [exact Fn| |exact R|exact Mi|exact Ms|exact Ml].
      rewrite Eq2. reflexivity.
Qed.
