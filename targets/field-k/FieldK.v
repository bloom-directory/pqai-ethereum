From Stdlib Require Import List NArith ZArith Bool Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From PQAI Require Import ArtifactBytes Termination.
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
End Addition.

Definition add_module := Build_module [signature] [add_function] [] [] [] [] [] None []
  [Build_module_export (list_byte_of_string "k_add") (MED_func 0%N)].

Lemma module_parses : run_parse_module k_bytes = Some add_module.
Proof. vm_compute. reflexivity. Qed.

Theorem add_accepted : FieldKContract.add k_bytes.
Proof.
  exists add_module. split; [exact module_parses |]. split.
  - repeat split. exists 0%N, add_function. repeat split. now left.
  - intros hfc memory runtime. split.
    + pose (inst := Build_moduleinst [signature] [0%N] [] [] [] [] [] []).
      exists (Build_store_record [FC_func_native signature inst add_function] [] [] [] [] []), inst, 0%N.
      split; [reflexivity |]. split.
      * constructor; [| constructor]. exists signature. now split.
      * exists 0%N. split; [now left | reflexivity].
    + intros s inst a Hlinked hs caller x y. apply (add_finishes hs s caller a inst).
      apply (linked_function _ _ _ _ _ 0%N _ Hlinked); [| reflexivity | reflexivity].
      intros i [H | []]. now injection H as <-.
Qed.
