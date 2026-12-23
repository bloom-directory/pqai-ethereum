From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From Specs Require FieldEContract TranscriptContract.
From PQAI Require Import ArtifactBytes FieldEMemory.
From PQAI Require FieldE.
From PQAI Require Import TranscriptSteps TranscriptMemory TranscriptCode TranscriptPasses.
Import ListNotations.
Local Open Scope list_scope.
Module F := FieldEContract.
Module T := TranscriptContract.

(* The module record and the first steps of cursor_call follow
   field-e/FieldE.v. *)
Definition cursor_function := Build_module_func 1%N (repeat (T_num T_i32) 6) (body cursor_code).
Definition cursor_module :=
  Build_module [F.signature; T.signature] [cursor_function] [] [] [] [] [] None
    [F.memory_import; T.codec_import 0%N]
    [Build_module_export (list_byte_of_string "transcript_cursor") (MED_func 1%N)].

(* The assembled bytes are this module, instruction by instruction. *)
Lemma module_parses : run_parse_module transcript_bytes = Some cursor_module.
Proof. vm_compute. reflexivity. Qed.

Lemma forall2_at {A B} (P : A -> B -> Prop) xs ys : Forall2 P xs ys ->
  forall i x y, nth_error xs i = Some x -> nth_error ys i = Some y -> P x y.
Proof.
  induction 1 as [| a b xs ys H _ IH]; intros [| i] x y X Y; cbn in *; try discriminate; [congruence|].
  now apply (IH i).
Qed.

(* The codec's bytes give one export the name e_codec, so the function the
   provider links under that name is the one its interface describes. *)
Definition named (label : string) (e : module_export) :=
  if list_eq_dec Byte.byte_eq_dec (modexp_name e) (list_byte_of_string label) then true else false.
Lemma one_codec em : run_parse_module e_bytes = Some em ->
  List.length (List.filter (named "e_codec") (mod_exports em)) = 1.
Proof.
  intro E. assert (C : option_map (fun m => List.length (List.filter (named "e_codec") (mod_exports m)))
    (run_parse_module e_bytes) = Some 1) by (vm_compute; reflexivity).
  rewrite E in C. now injection C.
Qed.
Lemma same_index em i j : run_parse_module e_bytes = Some em ->
  F.exported_as "e_codec" em i -> F.exported_as "e_codec" em j -> i = j.
Proof.
  intros E I J. pose proof (one_codec em E) as L.
  assert (Found : forall x, F.exported_as "e_codec" em x ->
    In (Build_module_export (list_byte_of_string "e_codec") (MED_func x))
      (List.filter (named "e_codec") (mod_exports em))).
  { intros x X. apply filter_In. split; [exact X|]. unfold named. cbn [modexp_name].
    now destruct (list_eq_dec _ _ _). }
  apply Found in I, J. destruct (List.filter _ _) as [| e [| e' es]]; try discriminate L.
  destruct I as [I | []], J as [J | []]. congruence.
Qed.

Section Linking.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Lemma codec_type em s ei ea ma : run_parse_module e_bytes = Some em -> F.interface "e_codec" em ->
  F.linked "e_codec" em s ei ea ma ->
  exists fn, lookup_N (s_funcs s) ea = Some fn /\ cl_type fn = F.signature.
Proof.
  intros E (_ & _ & _ & _ & _ & _ & _ & _ & j & fn & Ej & Fj & Tj)
    (_ & (imported & own & Funcs & Imp & Own) & _ & _ & i & Ei & Ai).
  rewrite (same_index em _ _ E Ei Ej), Funcs in Ai. unfold lookup_N in Ai, Fj.
  assert (Skip : N.to_nat (N.of_nat (List.length (F.function_imports em)) + j) =
    List.length imported + N.to_nat j).
  { rewrite N2Nat.inj_add, Nat2N.id. f_equal. exact (Forall2_length Imp). }
  rewrite Skip, nth_error_app2 in Ai by lia. rewrite Nat.add_comm, Nat.add_sub in Ai.
  destruct (forall2_at _ _ _ Own _ _ _ Fj Ai) as (ty & Ty & Fn).
  rewrite Tj in Ty. injection Ty as <-. exists (FC_func_native F.signature ei fn). now split.
Qed.

(* A store with both modules and one memory: the store that links the
   codec, with the cursor added as its last function. *)
Lemma linked_witness em : run_parse_module e_bytes = Some em -> F.interface "e_codec" em ->
  (exists s ei ea ma, F.linked "e_codec" em s ei ea ma) ->
  exists s inst a ma, T.linked cursor_module em s inst a ma.
Proof.
  intros E Face (s & ei & ea & ma & Link).
  destruct (codec_type em s ei ea ma E Face Link) as (codec & Codec & Ty). clear E Face.
  set (a := N.of_nat (List.length (s_funcs s))).
  set (inst := Build_moduleinst [F.signature; T.signature] [ea; a] [] [ma] [] [] [] []).
  set (s' := Build_store_record (s_funcs s ++ [FC_func_native T.signature inst cursor_function])
    (s_tables s) (s_mems s) (s_globals s) (s_elems s) (s_datas s)).
  assert (Old : forall x fn, lookup_N (s_funcs s) x = Some fn -> lookup_N (s_funcs s') x = Some fn).
  { intros x fn H. unfold lookup_N in *. cbn [s' s_funcs]. rewrite nth_error_app1; [exact H|].
    apply nth_error_Some. now rewrite H. }
  assert (New : lookup_N (s_funcs s') a = Some (FC_func_native T.signature inst cursor_function)).
  { unfold lookup_N, a. cbn [s' s_funcs]. rewrite Nat2N.id, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  pose proof Link as (Types & (imported & own & Funcs & Imp & Own) & Mi & Mem & Export).
  exists s', inst, a, ma. split.
  - split; [reflexivity|]. split.
    { exists [ea], [a]. split; [reflexivity|]. split; constructor; try constructor.
      - exists codec. split; [now apply Old|]. now rewrite Ty.
      - exists T.signature. split; [reflexivity|exact New]. }
    split; [reflexivity|]. split; [exact Mem|]. exists 1%N. split; [now left|reflexivity].
  - exists ei, ea. split.
    + split; [exact Types|]. split; [|split; [exact Mi|split; [exact Mem|exact Export]]].
      exists imported, own. split; [exact Funcs|]. split.
      * eapply Forall2_impl; [|exact Imp]. intros ty x (fn & Fn & T). exists fn. split; [now apply Old|exact T].
      * eapply Forall2_impl; [|exact Own]. intros fn x (ty & T & Fn). exists ty. split; [exact T|now apply Old].
    + constructor; [reflexivity|constructor].
Qed.

(* What the call leaves in the store is what the contract asks for. *)
Lemma answered_outcome s ma m p l cmds len out n r k x m' : lookup_N (s_mems s) ma = Some m ->
  answered p l cmds len out n r k m x m' ->
  T.outcome ma p l cmds len out n r k s (with_memory s ma m') x.
Proof.
  intros Ms [(V & -> & ->) | (V & proof & plan & Sp & Sc & Lp & Lc & A)].
  - left. split; [exact V|]. split; [reflexivity|]. now apply with_memory_same.
  - right. split; [exact V|]. exists m, proof, plan. split; [exact Ms|].
    split; [now apply slice_read|]. split; [now apply slice_read|].
    split; [exact Lp|]. split; [exact Lc|]. cbv zeta in A |- *.
    destruct A as [(No & -> & ->) | (Fits & -> & Type_kept & Length_kept & Answer & Rest)].
    + left. split; [exact No|]. split; [reflexivity|]. now apply with_memory_same.
    + right. split; [exact Fits|]. split; [reflexivity|].
      destruct (set_at _ _ _ m' Ms) as (Count & Here & There).
      unfold T.written, with_memory, upd_s_mem. cbn [s_funcs s_tables s_globals s_elems s_datas s_mems].
      do 5 (split; [reflexivity|]). split; [exact Count|]. split; [intros other N; apply There; lia|].
      exists m, m'. split; [exact Ms|]. split; [exact Here|]. split; [exact Type_kept|].
      split; [exact Length_kept|]. split; [now apply slice_read|].
      intros i Hi. apply Rest. pose proof (addr_z out). unfold bytes, byte in *. lia.
Qed.

Lemma cursor_call em s inst a ma : T.linked cursor_module em s inst a ma ->
  forall hs caller p l cmds len out n r k,
  F.finishes
    (fun final => exists t result, final = (hs, t, caller, v_to_e_list [F.word result]) /\
      T.outcome ma p l cmds len out n r k s t result)
    (hs, s, caller, v_to_e_list (List.map F.word [p; l; cmds; len; out; n; r; k]) ++ [AI_invoke a]).
Proof.
  intros [(_ & (imported & own & Funcs & Imp & Own) & Mi & (m & Ms & _ & Ml) & i & Export & Addr) _]
    hs caller p l cmds len out n r k.
  destruct Export as [E | []]. injection E as <-.
  inversion Imp as [| ty codec tys more_codecs _ Rest]; subst. inversion Rest; subst.
  inversion Own as [| fn addr fns more Entry Rest']; subst. rewrite Funcs in Addr.
  cbn in Addr. injection Addr as ->. destruct Entry as (ty' & Ty & Fn). cbn in Ty. injection Ty as <-.
  apply (call_run _ hs s caller inst ma m a 1%N (repeat (T_num T_i32) 8) 6 cursor_code
    [p; l; cmds; len; out; n; r; k] (answered p l cmds len out n r k m) Mi Ms);
    [rewrite Ml; reflexivity|exact Fn|reflexivity|reflexivity|now apply cursor_run|].
  intros x m' A. exists (with_memory s ma m'), x. split; [reflexivity|].
  now apply (answered_outcome s ma m).
Qed.
End Linking.

Lemma cursor_interface : T.interface cursor_module.
Proof.
  split; [|split; [reflexivity|]].
  - constructor; [now left|]. constructor; [|constructor]. right. exists 0%N.
    split; [reflexivity|]. left. now split.
  - split; [exists 0%N; split; [right; now left|reflexivity]|]. do 6 (split; [reflexivity|]).
    exists 0%N, cursor_function. split; [now left|]. now split.
Qed.

Theorem cursor_accepted : TranscriptContract.cursor transcript_bytes e_bytes.
Proof.
  split; [exact FieldE.codec_accepted|].
  destruct FieldE.codec_accepted as (em & Parse & Face & Codec).
  exists cursor_module, em. split; [exact module_parses|]. split; [exact Parse|].
  split; [exact cursor_interface|].
  intros hfc memory runtime. split.
  - exact (linked_witness em Parse Face (proj1 (Codec hfc memory runtime))).
  - intros s inst a ma Link. exact (cursor_call em s inst a ma Link).
Qed.
