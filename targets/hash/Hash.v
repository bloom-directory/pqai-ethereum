From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From PQAI Require Import Steps Determinacy Termination ArtifactBytes.
From Specs Require Import HashContract KeccakContract.
Import ListNotations.
Local Open Scope list_scope.
From PQAI Require Import KeccakSteps KeccakGuards KeccakMemory KeccakOps KeccakRound KeccakIO.
From PQAI Require Keccak.

(* The digest module, as assembled from targets/hash/hash.wat. *)
Definition i32c (z : Z) : basic_instruction := BI_const_num (VAL_int32 (I32.repr z)).
Definition i64c (z : Z) : basic_instruction := BI_const_num (VAL_int64 (I64.repr z)).
Definition load64 (off : N) := BI_load T_i64 None (Build_memarg off 3%N).
Definition store64 (off : N) := BI_store T_i64 None (Build_memarg off 3%N).


Definition digest_valid_expr : expr :=
  let p := Get 0%N in let l := Get 1%N in let q := Get 2%N in let n := Get 3%N in
  let r := Get 4%N in let k := Get 5%N in
  let v := Bin Band (fits p l) (fits q n) in
  let v := Bin Band v (fits r k) in
  let v := Bin Band v (apart p l q n) in
  let v := Bin Band v (apart p l r k) in
  Bin Band v (apart q n r k).

Definition digest_short_expr : expr :=
  Bin Bor (Bin Lt (Get 3%N) (Lit 32)) (Bin Lt (Get 5%N) (Lit 400)).

Definition digest_guards : list basic_instruction :=
  Keccak.guard (-2) (zero digest_valid_expr) ++ Keccak.guard (-1) digest_short_expr.

Definition zero_state : list basic_instruction := [
    BI_local_get 4%N;
    i64c (0);
    store64 0;
    BI_local_get 4%N;
    i64c (0);
    store64 8;
    BI_local_get 4%N;
    i64c (0);
    store64 16;
    BI_local_get 4%N;
    i64c (0);
    store64 24;
    BI_local_get 4%N;
    i64c (0);
    store64 32;
    BI_local_get 4%N;
    i64c (0);
    store64 40;
    BI_local_get 4%N;
    i64c (0);
    store64 48;
    BI_local_get 4%N;
    i64c (0);
    store64 56;
    BI_local_get 4%N;
    i64c (0);
    store64 64;
    BI_local_get 4%N;
    i64c (0);
    store64 72;
    BI_local_get 4%N;
    i64c (0);
    store64 80;
    BI_local_get 4%N;
    i64c (0);
    store64 88;
    BI_local_get 4%N;
    i64c (0);
    store64 96;
    BI_local_get 4%N;
    i64c (0);
    store64 104;
    BI_local_get 4%N;
    i64c (0);
    store64 112;
    BI_local_get 4%N;
    i64c (0);
    store64 120;
    BI_local_get 4%N;
    i64c (0);
    store64 128;
    BI_local_get 4%N;
    i64c (0);
    store64 136;
    BI_local_get 4%N;
    i64c (0);
    store64 144;
    BI_local_get 4%N;
    i64c (0);
    store64 152;
    BI_local_get 4%N;
    i64c (0);
    store64 160;
    BI_local_get 4%N;
    i64c (0);
    store64 168;
    BI_local_get 4%N;
    i64c (0);
    store64 176;
    BI_local_get 4%N;
    i64c (0);
    store64 184;
    BI_local_get 4%N;
    i64c (0);
    store64 192
].

Definition digest_setup : list basic_instruction := [
    BI_local_get 0%N;
    BI_local_set 6%N;
    BI_local_get 1%N;
    BI_local_set 7%N;
    BI_local_get 4%N;
    i32c (200);
    BI_binop T_i32 (Binop_i BOI_add);
    BI_local_set 8%N
].

Definition loop_body : list basic_instruction := [
      BI_local_get 7%N;
      i32c (136);
      BI_relop T_i32 (Relop_i (ROI_lt SX_U));
      BI_br_if 1%N;
      BI_local_get 8%N;
      BI_local_get 6%N;
      load64 0;
      BI_local_get 4%N;
      load64 0;
      BI_binop T_i64 (Binop_i BOI_xor);
      store64 0;
      BI_local_get 8%N;
      BI_local_get 6%N;
      load64 8;
      BI_local_get 4%N;
      load64 8;
      BI_binop T_i64 (Binop_i BOI_xor);
      store64 8;
      BI_local_get 8%N;
      BI_local_get 6%N;
      load64 16;
      BI_local_get 4%N;
      load64 16;
      BI_binop T_i64 (Binop_i BOI_xor);
      store64 16;
      BI_local_get 8%N;
      BI_local_get 6%N;
      load64 24;
      BI_local_get 4%N;
      load64 24;
      BI_binop T_i64 (Binop_i BOI_xor);
      store64 24;
      BI_local_get 8%N;
      BI_local_get 6%N;
      load64 32;
      BI_local_get 4%N;
      load64 32;
      BI_binop T_i64 (Binop_i BOI_xor);
      store64 32;
      BI_local_get 8%N;
      BI_local_get 6%N;
      load64 40;
      BI_local_get 4%N;
      load64 40;
      BI_binop T_i64 (Binop_i BOI_xor);
      store64 40;
      BI_local_get 8%N;
      BI_local_get 6%N;
      load64 48;
      BI_local_get 4%N;
      load64 48;
      BI_binop T_i64 (Binop_i BOI_xor);
      store64 48;
      BI_local_get 8%N;
      BI_local_get 6%N;
      load64 56;
      BI_local_get 4%N;
      load64 56;
      BI_binop T_i64 (Binop_i BOI_xor);
      store64 56;
      BI_local_get 8%N;
      BI_local_get 6%N;
      load64 64;
      BI_local_get 4%N;
      load64 64;
      BI_binop T_i64 (Binop_i BOI_xor);
      store64 64;
      BI_local_get 8%N;
      BI_local_get 6%N;
      load64 72;
      BI_local_get 4%N;
      load64 72;
      BI_binop T_i64 (Binop_i BOI_xor);
      store64 72;
      BI_local_get 8%N;
      BI_local_get 6%N;
      load64 80;
      BI_local_get 4%N;
      load64 80;
      BI_binop T_i64 (Binop_i BOI_xor);
      store64 80;
      BI_local_get 8%N;
      BI_local_get 6%N;
      load64 88;
      BI_local_get 4%N;
      load64 88;
      BI_binop T_i64 (Binop_i BOI_xor);
      store64 88;
      BI_local_get 8%N;
      BI_local_get 6%N;
      load64 96;
      BI_local_get 4%N;
      load64 96;
      BI_binop T_i64 (Binop_i BOI_xor);
      store64 96;
      BI_local_get 8%N;
      BI_local_get 6%N;
      load64 104;
      BI_local_get 4%N;
      load64 104;
      BI_binop T_i64 (Binop_i BOI_xor);
      store64 104;
      BI_local_get 8%N;
      BI_local_get 6%N;
      load64 112;
      BI_local_get 4%N;
      load64 112;
      BI_binop T_i64 (Binop_i BOI_xor);
      store64 112;
      BI_local_get 8%N;
      BI_local_get 6%N;
      load64 120;
      BI_local_get 4%N;
      load64 120;
      BI_binop T_i64 (Binop_i BOI_xor);
      store64 120;
      BI_local_get 8%N;
      BI_local_get 6%N;
      load64 128;
      BI_local_get 4%N;
      load64 128;
      BI_binop T_i64 (Binop_i BOI_xor);
      store64 128;
      BI_local_get 8%N;
      BI_local_get 4%N;
      load64 136;
      store64 136;
      BI_local_get 8%N;
      BI_local_get 4%N;
      load64 144;
      store64 144;
      BI_local_get 8%N;
      BI_local_get 4%N;
      load64 152;
      store64 152;
      BI_local_get 8%N;
      BI_local_get 4%N;
      load64 160;
      store64 160;
      BI_local_get 8%N;
      BI_local_get 4%N;
      load64 168;
      store64 168;
      BI_local_get 8%N;
      BI_local_get 4%N;
      load64 176;
      store64 176;
      BI_local_get 8%N;
      BI_local_get 4%N;
      load64 184;
      store64 184;
      BI_local_get 8%N;
      BI_local_get 4%N;
      load64 192;
      store64 192;
      BI_local_get 8%N;
      i32c (200);
      BI_local_get 4%N;
      i32c (200);
      i32c (0);
      i32c (0);
      BI_call 0%N;
      BI_drop;
      BI_local_get 6%N;
      i32c (136);
      BI_binop T_i32 (Binop_i BOI_add);
      BI_local_set 6%N;
      BI_local_get 7%N;
      i32c (136);
      BI_binop T_i32 (Binop_i BOI_sub);
      BI_local_set 7%N;
      BI_br 0%N
].

Definition main_block : basic_instruction :=
    BI_block (BT_valtype None) [BI_loop (BT_valtype None) loop_body].

Definition post_loop_prefix : list basic_instruction := [
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 0;
    store64 0;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 8;
    store64 8;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 16;
    store64 16;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 24;
    store64 24;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 32;
    store64 32;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 40;
    store64 40;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 48;
    store64 48;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 56;
    store64 56;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 64;
    store64 64;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 72;
    store64 72;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 80;
    store64 80;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 88;
    store64 88;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 96;
    store64 96;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 104;
    store64 104;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 112;
    store64 112;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 120;
    store64 120;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 128;
    store64 128;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 136;
    store64 136;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 144;
    store64 144;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 152;
    store64 152;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 160;
    store64 160;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 168;
    store64 168;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 176;
    store64 176;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 184;
    store64 184;
    BI_local_get 8%N;
    BI_local_get 4%N;
    load64 192;
    store64 192;
    BI_local_get 7%N;
    BI_local_set 9%N;
    BI_local_get 8%N;
    BI_local_set 10%N
].

Definition tail_body : list basic_instruction := [
      BI_local_get 9%N;
      BI_testop T_i32 TO_eqz;
      BI_br_if 1%N;
      BI_local_get 10%N;
      BI_local_get 10%N;
      BI_load T_i32 (Some (Tp_i8, SX_U)) (Build_memarg 0%N 0%N);
      BI_local_get 6%N;
      BI_load T_i32 (Some (Tp_i8, SX_U)) (Build_memarg 0%N 0%N);
      BI_binop T_i32 (Binop_i BOI_xor);
      BI_store T_i32 (Some Tp_i8) (Build_memarg 0%N 0%N);
      BI_local_get 10%N;
      i32c (1);
      BI_binop T_i32 (Binop_i BOI_add);
      BI_local_set 10%N;
      BI_local_get 6%N;
      i32c (1);
      BI_binop T_i32 (Binop_i BOI_add);
      BI_local_set 6%N;
      BI_local_get 9%N;
      i32c (1);
      BI_binop T_i32 (Binop_i BOI_sub);
      BI_local_set 9%N;
      BI_br 0%N
].

Definition tail_block : basic_instruction :=
    BI_block (BT_valtype None) [BI_loop (BT_valtype None) tail_body].

Definition digest_output : list basic_instruction := [
    BI_local_get 10%N;
    BI_local_get 10%N;
    BI_load T_i32 (Some (Tp_i8, SX_U)) (Build_memarg 0%N 0%N);
    i32c (1);
    BI_binop T_i32 (Binop_i BOI_xor);
    BI_store T_i32 (Some Tp_i8) (Build_memarg 0%N 0%N);
    BI_local_get 8%N;
    i32c (135);
    BI_binop T_i32 (Binop_i BOI_add);
    BI_local_set 11%N;
    BI_local_get 11%N;
    BI_local_get 11%N;
    BI_load T_i32 (Some (Tp_i8, SX_U)) (Build_memarg 0%N 0%N);
    i32c (128);
    BI_binop T_i32 (Binop_i BOI_xor);
    BI_store T_i32 (Some Tp_i8) (Build_memarg 0%N 0%N);
    BI_local_get 8%N;
    i32c (200);
    BI_local_get 4%N;
    i32c (200);
    i32c (0);
    i32c (0);
    BI_call 0%N;
    BI_drop;
    BI_local_get 2%N;
    BI_local_get 4%N;
    load64 0;
    store64 0;
    BI_local_get 2%N;
    BI_local_get 4%N;
    load64 8;
    store64 8;
    BI_local_get 2%N;
    BI_local_get 4%N;
    load64 16;
    store64 16;
    BI_local_get 2%N;
    BI_local_get 4%N;
    load64 24;
    store64 24;
    i32c (32)
].

Definition digest_body : list basic_instruction :=
  digest_guards ++ zero_state ++ digest_setup ++ [main_block] ++
  post_loop_prefix ++ [tail_block] ++ digest_output.

Definition digest_function :=
  Build_module_func 0%N (repeat (T_num T_i32) 6) digest_body.

Definition digest_module :=
  Build_module [FieldEContract.signature] [digest_function] [] [] [] [] [] None
    [FieldEContract.memory_import; HashContract.permute_import 0%N]
    [Build_module_export (list_byte_of_string "hash_digest") (MED_func 1%N)].

Lemma module_parses : run_parse_module hash_bytes = Some digest_module.
Proof. vm_compute. reflexivity. Qed.

Lemma digest_valid_ok p l q n r k :
  decides (eval [p;l;q;n;r;k] digest_valid_expr)
          (HashContract.digest_regions p l q n r k).
Proof.
  set (args := [p;l;q;n;r;k]).
  pose proof (both _ _ _ _
    (both _ _ _ _
      (both _ _ _ _
        (both _ _ _ _
          (both _ _ _ _
            (fits_ok args (Get 0%N) (Get 1%N))
            (fits_ok args (Get 2%N) (Get 3%N)))
          (fits_ok args (Get 4%N) (Get 5%N)))
        (apart_ok args (Get 0%N) (Get 1%N) (Get 2%N) (Get 3%N)))
      (apart_ok args (Get 0%N) (Get 1%N) (Get 4%N) (Get 5%N)))
    (apart_ok args (Get 2%N) (Get 3%N) (Get 4%N) (Get 5%N))) as H.
  unfold decides, HashContract.digest_regions in *.
  destruct H as [[E T]|[E T]]; [left|right]; split; try exact E;
    unfold args in T; cbn [eval nth N.to_nat Pos.to_nat] in T; tauto.
Qed.

Lemma digest_short_ok p l q n r k :
  decides (eval [p;l;q;n;r;k] digest_short_expr)
          (I32.unsigned n < 32 \/ I32.unsigned k < 400)%Z.
Proof.
  set (args := [p;l;q;n;r;k]).
  unfold digest_short_expr. change (eval args digest_short_expr) with
    (calc Bor (calc Lt (eval args (Get 3%N)) (eval args (Lit 32)))
              (calc Lt (eval args (Get 5%N)) (eval args (Lit 400)))).
  fold args. apply either; [apply less|apply less].
Qed.

Lemma digest_interface_ok : HashContract.digest_interface digest_module.
Proof.
  unfold HashContract.digest_interface.
  split.
  - change (Forall (HashContract.allowed digest_module)
      [FieldEContract.memory_import; HashContract.permute_import 0%N]).
    constructor.
    + left; reflexivity.
    + constructor.
      * right. exists 0%N. split; [reflexivity|]. right; reflexivity.
      * constructor.
  - split. { cbn. reflexivity. }
    split.
    + exists 0%N. cbn. right; left; reflexivity.
    + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      exists 0%N, digest_function. split.
      { cbn. left; reflexivity. }
      split; [reflexivity|reflexivity].
Qed.


Section Witness.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Lemma digest_linked_witness :
  exists s inst a ma, HashContract.digest_linked digest_module Keccak.keccak_module s inst a ma.
Proof.
  pose (ikh := Build_moduleinst [KeccakContract.signature; round_signature]
                  [1%N; 2%N] [] [0%N] [] [] [] []).
  pose (ih := Build_moduleinst [FieldEContract.signature]
                  [1%N; 0%N] [] [0%N] [] [] [] []).
  pose (mem := Build_meminst FieldEContract.limits4G (mem_make (2^32)%N)).
  pose (s := Build_store_record
    [FC_func_native FieldEContract.signature ih digest_function;
     FC_func_native KeccakContract.signature ikh Keccak.entry_function;
     FC_func_native round_signature ikh round_function] [] [mem] [] [] []).
  exists s, ih, 0%N, 0%N.
  split.
  - (* FieldEContract.linked "hash_digest" digest_module s ih 0 0 *)
    repeat split.
    + exists [1%N], [0%N]. split; [reflexivity|]. split.
      * constructor.
        -- exists (FC_func_native KeccakContract.signature ikh Keccak.entry_function).
           split; reflexivity.
        -- constructor.
      * constructor.
        -- exists FieldEContract.signature. split; reflexivity.
        -- constructor.
    + exists mem. split; [reflexivity|]. split; [reflexivity|].
      change FieldEContract.limits4G with (Build_limits 65536%N (Some 65536%N)).
      exact (mem_make_length (2^32)%N).
    + exists 1%N. split; [cbn; left; reflexivity|reflexivity].
  - (* keccak linked + import mapping *)
    exists ikh, 1%N. split.
    + repeat split.
      * constructor.
        -- exists KeccakContract.signature. split; reflexivity.
        -- constructor.
           ++ exists round_signature. split; reflexivity.
           ++ constructor.
      * exists mem. split; [reflexivity|]. split; [reflexivity|].
        exact (mem_make_length (2^32)%N).
      * exists 0%N. split; [cbn; left; reflexivity|reflexivity].
    + (* Forall2 imports mapping *)
      cbn. constructor.
      * intro H. reflexivity.
      * constructor.
Qed.
End Witness.

Fixpoint zeros (j n : nat) : list basic_instruction :=
  match n with
  | O => []
  | S k => BI_local_get 4%N :: i64c 0 :: store64 (N.of_nat (8 * j)) :: zeros (S j) k
  end.

Lemma zeros_eq_zero_state : zeros 0 25 = zero_state.
Proof. vm_compute. reflexivity. Qed.

Section Zeros.
Context {hfc : host_function_class} {memory : BlockUpdateMemory} {runtime : @host hfc memory}.

Lemma zeros_run (goal : state -> Prop) hs caller inner ma r tail :
  lookup_N (f_locs inner) 4%N = Some (word r) ->
  inst_mems (f_inst inner) = [ma] ->
  forall n j s m,
  lookup_N (s_mems s) ma = Some m ->
  (offset r + N.of_nat (8 * (j + n)) <= mem_length m)%N ->
  (forall t m', untouched ma s t -> lookup_N (s_mems t) ma = Some m' ->
     meminst_type m' = meminst_type m -> mem_length m' = mem_length m ->
     slice m' (offset r + N.of_nat (8 * j))%N (encode (repeat (I64.repr 0) n)) ->
     (forall i, (i < offset r + N.of_nat (8 * j) \/
        offset r + N.of_nat (8 * (j + n)) <= i)%N ->
        mem_lookup i (meminst_data m') = mem_lookup i (meminst_data m)) ->
     finishes goal (running hs t caller inner tail)) ->
  finishes goal (running hs s caller inner (to_e_list (zeros j n) ++ tail)).
Proof.
  intros Q Mi.
  induction n as [|n IH]; intros j s m Ms B H.
  - cbn [zeros to_e_list]. cbn.
    apply (H s m); try reflexivity; try assumption.
    + unfold untouched. repeat split; auto.
    + intros i E. cbn in E. lia.
  - cbn [zeros] in *. cbn [List.length] in B.
    destruct (store_word s (f_inst inner) ma m (offset r) (N.of_nat (8 * j)) (I64.repr 0) Mi Ms ltac:(lia))
      as (u & mu & W & U & Mu & T & L & X & O).
    apply (local_get_code _ (step _) hs s caller inner [] 4%N (word r)); [exact Q|].
    apply (store_code _ hs s u caller inner [] r (N.of_nat (8 * j)) (I64.repr 0)); [exact W|].
    cbn [v_to_e_list app].
    apply (IH (S j) u mu Mu ltac:(rewrite L; replace (S j + n) with (j + S n) by lia; exact B)).
    intros t mt Ut Mt Tt Lt Y R.
    apply (H t mt); [eapply untouched_trans; eassumption|exact Mt|congruence|congruence| |].
    + change (slice mt (offset r + N.of_nat (8 * j))%N
                (limb_bytes (I64.repr 0) ++ encode (repeat (I64.repr 0) n))).
      apply slice_app.
      * intros i E. change (i < 8) in E. rewrite R by lia. exact (X i E).
      * change (List.length (limb_bytes (I64.repr 0))) with 8.
        replace (offset r + N.of_nat (8 * j) + N.of_nat 8)%N with
          (offset r + N.of_nat (8 * S j))%N by lia. exact Y.
    + intros i E. cbn [List.length] in E. rewrite R by lia. apply O. lia.
Qed.
Lemma set_step32 (goal : state -> Prop) hs s caller inner updated vs j w tail :
  f_inst updated = f_inst inner ->
  N.to_nat j < List.length (f_locs inner) ->
  (forall d, f_locs updated = seq.set_nth d (f_locs inner) (N.to_nat j) (word w)) ->
  finishes goal (running hs s caller updated (v_to_e_list vs ++ tail)) ->
  finishes goal (running hs s caller inner
    (v_to_e_list vs ++ v_to_e (word w) :: AI_basic (BI_local_set j) :: tail)).
Proof.
  intros Hi Hj Hl.
  eapply outer_step with (i := AI_basic (BI_local_set j)); [|exact I| |].
  - rewrite focus_values. reflexivity.
  - exact (local_set_step (hs,s) inner updated j (word w) (word w) vs tail Hi Hj (Hl _)).
  - intros hs' s' f' es' Hstep.
    assert (Hf : focus (v_to_e_list vs ++ v_to_e (word w) :: AI_basic (BI_local_set j) :: tail) =
      Some (v_to_e_list vs ++ [v_to_e (word w)], AI_basic (BI_local_set j), tail))
      by (rewrite focus_values; reflexivity).
    destruct (set_focus _ _ _ _ _ _ _ _ Hstep _ _ _ Hf)
      as (-> & -> & Hinst & below & v & d & Hb & -> & Hlocs).
    apply app_inj_tail in Hb as [<- Hv].
    assert (v = word w) by (destruct v as [n|n|r]; [now injection Hv as <-|discriminate|destruct r; discriminate]).
    subst v. specialize (Hl d). destruct f', updated. cbn in *. repeat split; congruence.
Qed.

(* The frame after the setup instructions: local 6 = input pointer,
   local 7 = remaining length, local 8 = pointer to the working state. *)
Definition dz : value := VAL_num (bitzero T_i32).

Lemma digest_setup_run (goal : state -> Prop) hs s caller inst p l q n r k rest :
  finishes goal (running hs s caller
      (Build_frame (map word [p;l;q;n;r;k] ++
                    [word p; word l; word (I32.add r (I32.repr 200))] ++
                    repeat dz 3) inst) rest) ->
  finishes goal (running hs s caller
      (Build_frame (map word [p;l;q;n;r;k] ++ repeat dz 6) inst)
      (to_e_list digest_setup ++ rest)).
Proof.
  intro H.
  pose (A := map word [p;l;q;n;r;k]).
  pose (inner0 := Build_frame (A ++ repeat dz 6) inst).
  pose (inner1 := Build_frame (A ++ [word p] ++ repeat dz 5) inst).
  pose (inner2 := Build_frame (A ++ [word p; word l] ++ repeat dz 4) inst).
  pose (inner3 := Build_frame (A ++ [word p; word l; word (I32.add r (I32.repr 200))] ++ repeat dz 3) inst).
  change (finishes goal (running hs s caller inner0 (to_e_list digest_setup ++ rest))).
  cbn [digest_setup to_e_list].
  (* local.get 0 *)
  eapply (Termination.local_get_code _ (KeccakContract.step _) hs s caller inner0 [] 0%N (word p)).
  { cbn [lookup_N f_locs inner0 A]. reflexivity. }
  (* local.set 6 *)
  eapply (set_step32 goal hs s caller inner0 inner1 [] 6%N p _).
  { reflexivity. }
  { cbn [f_locs inner0 A]. vm_compute. lia. }
  { intro d. cbn [f_locs inner1 inner0 A]. reflexivity. }
  change (finishes goal (running hs s caller inner1
      (v_to_e_list [] ++ to_e_list (BI_local_get 1%N :: BI_local_set 7%N ::
         BI_local_get 4%N :: BI_const_num (VAL_int32 (I32.repr 200)) ::
         BI_binop T_i32 (Binop_i BOI_add) :: BI_local_set 8%N :: nil) ++ rest))).
  (* local.get 1 *)
  eapply (Termination.local_get_code _ (KeccakContract.step _) hs s caller inner1 [] 1%N (word l)).
  { cbn [lookup_N f_locs inner1 A]. reflexivity. }
  (* local.set 7 *)
  eapply (set_step32 goal hs s caller inner1 inner2 [] 7%N l _).
  { reflexivity. }
  { cbn [f_locs inner1 A]. vm_compute. lia. }
  { intro d. cbn [f_locs inner2 inner1 A]. reflexivity. }
  change (finishes goal (running hs s caller inner2
      (v_to_e_list [] ++ to_e_list (BI_local_get 4%N :: BI_const_num (VAL_int32 (I32.repr 200)) ::
         BI_binop T_i32 (Binop_i BOI_add) :: BI_local_set 8%N :: nil) ++ rest))).
  (* local.get 4 *)
  eapply (Termination.local_get_code _ (KeccakContract.step _) hs s caller inner2 [] 4%N (word r)).
  { cbn [lookup_N f_locs inner2 A]. reflexivity. }
  change (finishes goal (running hs s caller inner2
      (v_to_e_list [] ++ i32_value r ::
         AI_basic (BI_const_num (VAL_int32 (I32.repr 200))) ::
         AI_basic (BI_binop T_i32 (Binop_i BOI_add)) :: to_e_list (BI_local_set 8%N :: nil) ++ rest))).
  (* i32.add *)
  eapply (binop_i32_code _ hs s caller inner2 [] r (I32.repr 200) BOI_add (I32.add r (I32.repr 200)) _).
  { reflexivity. }
  (* local.set 8 *)
  eapply (set_step32 goal hs s caller inner2 inner3 [] 8%N (I32.add r (I32.repr 200)) _).
  { reflexivity. }
  { cbn [f_locs inner2 A]. vm_compute. lia. }
  { intro d. cbn [f_locs inner3 inner2 A]. reflexivity. }
  rewrite <- (app_nil_l rest).
  exact H.
Qed.

End Zeros.


Section BlockInv.
Context {hfc : host_function_class} {memory : BlockUpdateMemory} {runtime : @host hfc memory}.

Lemma reduce_block_inv hs s f (body : list basic_instruction) tail hs' s' f' es' :
  reduce hs s f (AI_basic (BI_block (BT_valtype None) body) :: tail) hs' s' f' es' ->
  hs' = hs /\ s' = s /\ f' = f /\ es' = AI_label 0 [] (to_e_list body) :: tail.
Proof.
  intro H.
  remember (AI_basic (BI_block (BT_valtype None) body) :: tail) as es0 eqn:Ees in H |- *.
  revert body tail Ees.
  induction H; intros body tail Ees; try discriminate; try assumption.
  - (* r_simple *)
    subst e. inversion H; subst.
    + destruct ref; cbn [vref_to_e] in H0; discriminate H0.
    + destruct v as [a | b | c]; cbn [v_to_e] in H1.
      * discriminate H1.
      * discriminate H1.
      * destruct c; cbn [vref_to_e] in H1; discriminate H1.
    + destruct v1 as [a | b | c]; cbn [v_to_e] in H0.
      * discriminate H0.
      * discriminate H0.
      * destruct c; cbn [vref_to_e] in H0; discriminate H0.
    + destruct v1 as [a | b | c]; cbn [v_to_e] in H0.
      * discriminate H0.
      * discriminate H0.
      * destruct c; cbn [vref_to_e] in H0; discriminate H0.
    + destruct v as [a | b | c]; cbn [v_to_e] in H1.
      * discriminate H1.
      * discriminate H1.
      * destruct c; cbn [vref_to_e] in H1; discriminate H1.
    + destruct lh as [vs t0 | k vs nn es1 lh' es2].
      * (* LH_base *)
        cbn [lfill seq.cat List.app] in H1.
        destruct vs as [| v vs'].
        -- cbn in H1. discriminate H1.
        -- cbn [v_to_e_list List.app seq.cat] in H1.
           destruct v as [a | b | c]; cbn [v_to_e] in H1.
           ++ discriminate H1.
           ++ discriminate H1.
           ++ destruct c; cbn [vref_to_e] in H1; discriminate H1.
      * (* LH_rec *)
        cbn [lfill seq.cat List.app] in H1.
        destruct vs as [| v vs'].
        -- cbn [v_to_e_list List.app seq.cat] in H1. discriminate H1.
        -- cbn [v_to_e_list List.app seq.cat] in H1.
           destruct v as [a | b | c]; cbn [v_to_e] in H1.
           ++ discriminate H1.
           ++ discriminate H1.
           ++ destruct c; cbn [vref_to_e] in H1; discriminate H1.
  - (* r_block *)
    destruct vs as [| v vs'].
    + destruct tail as [| t ts].
      * cbn [seq.cat List.app] in Ees. injection Ees as Hbe Hnil.
        subst tb. subst es.
        cbn [expand] in H. injection H as Ht1 Ht2. subst t1s t2s.
        cbn in H3. subst m.
        repeat split; try reflexivity. Show.
      * cbn [seq.cat List.app] in Ees. injection Ees as Hbe Hnil Heq. discriminate Heq.
    + cbn [seq.cat List.app] in Ees. injection Ees as Hv _.
      exfalso. rewrite Hv in H0. cbn [const_list List.forallb is_const e_to_v_opt e_to_vref_opt] in H0. discriminate H0.
  - (* r_loop *)
    destruct vs as [| v vs'].
    + cbn [seq.cat List.app] in Ees. injection Ees as Hbe Hnil. discriminate Hbe.
    + cbn [seq.cat List.app] in Ees. injection Ees as Hv _.
      exfalso. rewrite Hv in H0. cbn [const_list List.forallb is_const e_to_v_opt e_to_vref_opt] in H0. discriminate H0.
  - (* return_call_indirect success *)
    destruct v as [a0 | b0 | c0]; cbn [v_to_e] in Ees.
    + injection Ees as Hbe Hnil. discriminate Hbe.
    + injection Ees as Hbe Hnil. discriminate Hbe.
    + destruct c0; cbn [vref_to_e] in Ees; injection Ees as Hbe Hnil; discriminate Hbe.
  - (* return_call_indirect failure *)
    destruct v as [a0 | b0 | c0]; cbn [v_to_e] in Ees.
    + injection Ees as Hbe Hnil. discriminate Hbe.
    + injection Ees as Hbe Hnil. discriminate Hbe.
    + destruct c0; cbn [vref_to_e] in Ees; injection Ees as Hbe Hnil; discriminate Hbe.
  - (* r_invoke_native *)
    subst ves.
    destruct vs as [| v vs'].
    + cbn [v_to_e_list List.app seq.cat] in Ees. injection Ees as Hbe Hnil. discriminate Hbe.
    + cbn [v_to_e_list List.app seq.cat] in Ees.
      destruct v as [a0 | b0 | c0]; cbn [v_to_e] in Ees.
      * injection Ees as Hbe Hnil. discriminate Hbe.
      * injection Ees as Hbe Hnil. discriminate Hbe.
      * destruct c0; cbn [vref_to_e] in Ees; injection Ees as Hbe Hnil; discriminate Hbe.
  - (* invoke_host_success *)
    subst ves.
    destruct vcs as [| v vs'].
    + cbn [v_to_e_list List.app seq.cat] in Ees. injection Ees as Hbe Hnil. discriminate Hbe.
    + cbn [v_to_e_list List.app seq.cat] in Ees.
      destruct v as [a0 | b0 | c0]; cbn [v_to_e] in Ees.
      * injection Ees as Hbe Hnil. discriminate Hbe.
      * injection Ees as Hbe Hnil. discriminate Hbe.
      * destruct c0; cbn [vref_to_e] in Ees; injection Ees as Hbe Hnil; discriminate Hbe.
  - (* invoke_host_diverge *)
    subst ves.
    destruct vcs as [| v vs'].
    + cbn [v_to_e_list List.app seq.cat] in Ees. injection Ees as Hbe Hnil. discriminate Hbe.
    + cbn [v_to_e_list List.app seq.cat] in Ees.
      destruct v as [a0 | b0 | c0]; cbn [v_to_e] in Ees.
      * injection Ees as Hbe Hnil. discriminate Hbe.
      * injection Ees as Hbe Hnil. discriminate Hbe.
      * destruct c0; cbn [vref_to_e] in Ees; injection Ees as Hbe Hnil; discriminate Hbe.
  - (* local_set *)
    destruct v as [a0 | b0 | c0]; cbn [v_to_e] in Ees.
    + injection Ees as Hbe Hnil. discriminate Hbe.
    + injection Ees as Hbe Hnil. discriminate Hbe.
    + destruct c0; cbn [vref_to_e] in Ees; injection Ees as Hbe Hnil; discriminate Hbe.
  - (* global_set *)
    destruct v as [a0 | b0 | c0]; cbn [v_to_e] in Ees.
    + injection Ees as Hbe Hnil. discriminate Hbe.
    + injection Ees as Hbe Hnil. discriminate Hbe.
    + destruct c0; cbn [vref_to_e] in Ees; injection Ees as Hbe Hnil; discriminate Hbe.
  - (* table_grow *)
    destruct tabinit; cbn [vref_to_e] in Ees; injection Ees as Hbe Hnil; discriminate Hbe.
  - (* table_grow failure *)
    destruct tabinit; cbn [vref_to_e] in Ees; injection Ees as Hbe Hnil; discriminate Hbe.
  - (* r_label *)
    destruct lh as [vs t0 | k vs nn es1 lh' es2].
    + (* LH_base *)
      cbn [lfill seq.cat List.app] in H0, H1.
      destruct vs as [| v vs'].
      * cbn [v_to_e_list List.app] in H0.
        destruct es as [| e es''].
        -- exfalso. destruct (step_focus _ _ _ _ _ _ _ _ H) as (b & r & a & Hf & _).
           cbn [focus] in Hf. discriminate Hf.
        -- cbn in H0. rewrite Ees in H0. injection H0 as He Hseq. subst e.
           destruct es'' as [| e' es''']; cbn in Hseq.
           ++ destruct (IHreduce body [] eq_refl) as (A & B & C & D).
              repeat split; auto.
              rewrite <- H1, D. cbn. rewrite <- Hseq. reflexivity.
           ++ destruct (IHreduce body (e' :: es''') eq_refl) as (A & B & C & D).
              repeat split; auto.
              rewrite <- H1, D. cbn. rewrite <- Hseq. reflexivity.
      * cbn in H0. rewrite Ees in H0.
        destruct v as [a | b | c]; cbn [v_to_e] in H0.
        -- injection H0 as Hhead _. discriminate Hhead.
        -- injection H0 as Hhead _. discriminate Hhead.
        -- destruct c; cbn [vref_to_e] in H0; injection H0 as Hhead _; discriminate Hhead.
    + (* LH_rec *)
      cbn [lfill seq.cat List.app] in H0.
      destruct vs as [| v vs'].
      * cbn in H0. rewrite Ees in H0. injection H0 as Hhead _. discriminate Hhead.
      * cbn in H0. rewrite Ees in H0.
        destruct v as [a | b | c]; cbn [v_to_e] in H0.
        -- injection H0 as Hhead _. discriminate Hhead.
        -- injection H0 as Hhead _. discriminate Hhead.
        -- destruct c; cbn [vref_to_e] in H0; injection H0 as Hhead _; discriminate Hhead.
Qed.
End BlockInv.

Section BlockStep.
Context {hfc : host_function_class} {memory : BlockUpdateMemory} {runtime : @host hfc memory}.

Lemma lfill_not_block (body : list basic_instruction) tail i (hole : lholed i)
    (vs : list administrative_instruction) (jump : administrative_instruction) :
  const_list vs = true ->
  (jump = AI_basic BI_return \/ (exists a, jump = AI_return_invoke a) \/
     (exists j, jump = AI_basic (BI_br j))) ->
  AI_basic (BI_block (BT_valtype None) body) :: tail <> lfill hole (vs ++ [jump]).
Proof.
  intros Hc Hj E.
  destruct hole as [vs0 t0 | k vs0 nn es1 lh' es2].
  - cbn in E.
    destruct vs0 as [| v vs0'].
    + cbn in E.
      destruct vs as [| v vs'].
      * cbn in E. injection E as Hh _.
        destruct Hj as [Hj | [Hj | Hj]].
        -- rewrite Hj in Hh. discriminate Hh.
        -- destruct Hj as (a & Hj). rewrite Hj in Hh. discriminate Hh.
        -- destruct Hj as (j & Hj). rewrite Hj in Hh. discriminate Hh.
      * cbn in E. injection E as Hv _.
        rewrite <- Hv in Hc. cbn [const_list List.forallb is_const e_to_v_opt e_to_vref_opt] in Hc. discriminate Hc.
    + cbn in E.
      destruct v as [a|b|c]; cbn [v_to_e] in E.
      -- injection E as Hh _. discriminate Hh.
      -- injection E as Hh _. discriminate Hh.
      -- destruct c as [t|a0|e0]; cbn [vref_to_e] in E; injection E as Hh _; discriminate Hh.
  - cbn in E.
    destruct vs0 as [| v vs0'].
    + cbn in E. injection E as Hh _. discriminate Hh.
    + cbn in E.
      destruct v as [a|b|c]; cbn [v_to_e] in E.
      -- injection E as Hh _. discriminate Hh.
      -- injection E as Hh _. discriminate Hh.
      -- destruct c as [t|a0|e0]; cbn [vref_to_e] in E; injection E as Hh _; discriminate Hh.
Qed.

Lemma lfill_not_label (body : list basic_instruction) tail i (hole : lholed i)
    (vs : list administrative_instruction) (jump : administrative_instruction) :
  const_list vs = true ->
  (jump = AI_basic BI_return \/ (exists a, jump = AI_return_invoke a)) ->
  [AI_label 1 [] (AI_basic (BI_block (BT_valtype None) body) :: tail)] <> lfill hole (vs ++ [jump]).
Proof.
  intros Hc Hj E.
  destruct hole as [vs0 t0 | k vs0 nn es1 lh' es2].
  - cbn in E.
    destruct vs0 as [| v vs0'].
    + cbn in E.
      destruct vs as [| v vs'].
      * cbn in E. injection E as Hjump _.
        destruct Hj as [Hj | Hj].
        -- rewrite Hj in Hjump. discriminate Hjump.
        -- destruct Hj as (a & Hj). rewrite Hj in Hjump. discriminate Hjump.
      * cbn in E. injection E as Hv _.
        rewrite <- Hv in Hc. cbn [const_list List.forallb is_const e_to_v_opt e_to_vref_opt] in Hc. discriminate Hc.
    + cbn in E.
      destruct v as [a|b|c]; cbn [v_to_e] in E.
      -- injection E as Hh _. discriminate Hh.
      -- injection E as Hh _. discriminate Hh.
      -- destruct c as [t|a0|e0]; cbn [vref_to_e] in E; injection E as Hh _; discriminate Hh.
  - cbn in E.
    destruct vs0 as [| v vs0'].
    + cbn in E. injection E as Hnn Hes1 Hl Hes2.
      exfalso.
      refine (lfill_not_block body tail k lh' vs jump Hc _ Hl).
      destruct Hj as [Hj | Hj]; [left; exact Hj | right; left; exact Hj].
    + cbn in E.
      destruct v as [a|b|c]; cbn [v_to_e] in E.
      -- injection E as Hh _. discriminate Hh.
      -- injection E as Hh _. discriminate Hh.
      -- destruct c as [t|a0|e0]; cbn [vref_to_e] in E; injection E as Hh _; discriminate Hh.
Qed.

Lemma block_step (goal : state -> Prop) hs s caller inner (body : list basic_instruction) tail :
  finishes goal (running hs s caller inner (AI_label 0 [] (to_e_list body) :: tail)) ->
  finishes goal (running hs s caller inner (AI_basic (BI_block (BT_valtype None) body) :: tail)).
Proof.
  intro Hnext.
  eapply (forced (KeccakContract.finishes goal) (KeccakContract.step goal))
    with (next := running hs s caller inner (AI_label 0 [] (to_e_list body) :: tail)).
  - change (reduce hs s caller
        [AI_frame 1 inner [AI_label 1 [] (AI_basic (BI_block (BT_valtype None) body) :: tail)]]
        hs s caller
        [AI_frame 1 inner [AI_label 1 [] (AI_label 0 [] (to_e_list body) :: tail)]]).
    apply wrapper_step.
    eapply r_label with (lh := LH_base [] tail)
        (es := [AI_basic (BI_block (BT_valtype None) body)])
        (es' := [AI_label 0 [] (to_e_list body)])
        (les := AI_basic (BI_block (BT_valtype None) body) :: tail)
        (les' := AI_label 0 [] (to_e_list body) :: tail).
    + eapply r_block with (vs := []) (n := 0) (m := 0) (tb := BT_valtype None)
                          (t1s := []) (t2s := []) (es := body)
                          (f := inner) (s := s) (hs := hs).
      cbn [expand]. reflexivity.
      reflexivity.
      reflexivity.
      reflexivity.
      reflexivity.
      cbn. reflexivity.
      cbn. reflexivity.
  - intros t Hred.
    destruct t as [[[hs' s'] caller'] es'].
    unfold reduce_tuple, running in Hred. cbn [fst snd] in Hred.
    destruct (step_focus _ _ _ _ _ _ _ _ Hred) as (b & redex & a & Hfoc & Hallowed).
    cbn [focus] in Hfoc. injection Hfoc as Hb Hredex Ha. subst b redex a.
    simpl in Hallowed.
    destruct Hallowed as [HL | HR].
    + destruct HL as (Hcaller & inner' & body' & Hred2 & Hes').
      destruct (step_focus _ _ _ _ _ _ _ _ Hred2) as (b2 & redex2 & a2 & Hfoc2 & Hallowed2).
      cbn [focus] in Hfoc2. injection Hfoc2 as Hb2 Hredex2 Ha2. subst b2 redex2 a2.
      simpl in Hallowed2.
      destruct Hallowed2 as [HL2 | HR2].
      * destruct HL2 as (body'' & Hred3 & Hes'').
        pose proof (reduce_block_inv hs s inner body tail hs' s' inner' body'' Hred3) as Hinv.
        destruct Hinv as (E1 & E2 & E3 & E4).
        subst hs' s' inner' body''.
        rewrite Hcaller. rewrite Hes'. rewrite Hes''. cbn. reflexivity.
      * destruct HR2 as (Hs1 & Hs2 & Hs3 & HD).
        subst hs' s' inner' caller'.
        destruct HD as [[Hf _] | [Ht | Hbr]].
        -- discriminate Hf.
        -- injection Ht as Hh _. discriminate Hh.
        -- destruct Hbr as (i & hole & vs & Hc & Hl).
           exfalso.
           refine (lfill_not_block body tail i hole vs (AI_basic (BI_br (N.of_nat i))) Hc _ Hl).
           right; right; exists (N.of_nat i); reflexivity.
    + destruct HR as (Hs1 & Hs2 & Hs3 & HD).
      subst hs' s' caller'.
      destruct HD as [HD1 | HD2].
      -- destruct HD1 as (Hf & _). discriminate Hf.
      -- destruct HD2 as [Ht | Hbr].
         ++ injection Ht as Hh. discriminate Hh.
         ++ destruct Hbr as (i & hole & vs & jump & Hc & Hj & Hl).
            exfalso.
            exact (lfill_not_label body tail i hole vs jump Hc Hj Hl).
  - exact Hnext.
Qed.
End BlockStep.

Section LoopInv.
Context {hfc : host_function_class} {memory : BlockUpdateMemory} {runtime : @host hfc memory}.

Lemma reduce_loop_inv hs s f (body : list basic_instruction) tail hs' s' f' es' :
  reduce hs s f (AI_basic (BI_loop (BT_valtype None) body) :: tail) hs' s' f' es' ->
  hs' = hs /\ s' = s /\ f' = f /\
  es' = AI_label 0 [AI_basic (BI_loop (BT_valtype None) body)] (to_e_list body) :: tail.
Proof.
  intro H.
  remember (AI_basic (BI_loop (BT_valtype None) body) :: tail) as es0 eqn:Ees in H |- *.
  revert body tail Ees.
  induction H; intros body tail Ees; try discriminate; try assumption.
  - (* r_simple *)
    subst e. inversion H; subst.
    + destruct ref; cbn [vref_to_e] in H0; discriminate H0.
    + destruct v as [a | b | c]; cbn [v_to_e] in H1.
      * discriminate H1.
      * discriminate H1.
      * destruct c; cbn [vref_to_e] in H1; discriminate H1.
    + destruct v1 as [a | b | c]; cbn [v_to_e] in H0.
      * discriminate H0.
      * discriminate H0.
      * destruct c; cbn [vref_to_e] in H0; discriminate H0.
    + destruct v1 as [a | b | c]; cbn [v_to_e] in H0.
      * discriminate H0.
      * discriminate H0.
      * destruct c; cbn [vref_to_e] in H0; discriminate H0.
    + destruct v as [a | b | c]; cbn [v_to_e] in H1.
      * discriminate H1.
      * discriminate H1.
      * destruct c; cbn [vref_to_e] in H1; discriminate H1.
    + destruct lh as [vs t0 | k vs nn es1 lh' es2].
      * (* LH_base *)
        cbn [lfill seq.cat List.app] in H1.
        destruct vs as [| v vs'].
        -- cbn in H1. discriminate H1.
        -- cbn [v_to_e_list List.app seq.cat] in H1.
           destruct v as [a | b | c]; cbn [v_to_e] in H1.
           ++ discriminate H1.
           ++ discriminate H1.
           ++ destruct c; cbn [vref_to_e] in H1; discriminate H1.
      * (* LH_rec *)
        cbn [lfill seq.cat List.app] in H1.
        destruct vs as [| v vs'].
        -- cbn [v_to_e_list List.app seq.cat] in H1. discriminate H1.
        -- cbn [v_to_e_list List.app seq.cat] in H1.
           destruct v as [a | b | c]; cbn [v_to_e] in H1.
           ++ discriminate H1.
           ++ discriminate H1.
           ++ destruct c; cbn [vref_to_e] in H1; discriminate H1.
  - (* r_block *)
    destruct vs as [| v vs'].
    + cbn [seq.cat List.app] in Ees. injection Ees as Hbe Hnil. discriminate Hbe.
    + cbn [seq.cat List.app] in Ees. injection Ees as Hv _.
      exfalso. rewrite Hv in H0. cbn [const_list List.forallb is_const e_to_v_opt e_to_vref_opt] in H0. discriminate H0.
  - (* r_loop *)
    destruct vs as [| v vs'].
    + destruct tail as [| t ts].
      * cbn [seq.cat List.app] in Ees. injection Ees as Htb Hes. subst tb es.
        cbn [expand] in H. injection H as Ht1 Ht2. subst t1s t2s.
        cbn in H2. subst n.
        repeat split; try reflexivity.
      * cbn [seq.cat List.app] in Ees. injection Ees as Htb Hes Hnil. discriminate Hnil.
    + cbn [seq.cat List.app] in Ees. injection Ees as Hv _.
      exfalso. rewrite Hv in H0. cbn [const_list List.forallb is_const e_to_v_opt e_to_vref_opt] in H0. discriminate H0.

  - (* return_call_indirect success *)
    destruct v as [a0 | b0 | c0]; cbn [v_to_e] in Ees.
    + injection Ees as Hbe Hnil. discriminate Hbe.
    + injection Ees as Hbe Hnil. discriminate Hbe.
    + destruct c0; cbn [vref_to_e] in Ees; injection Ees as Hbe Hnil; discriminate Hbe.
  - (* return_call_indirect failure *)
    destruct v as [a0 | b0 | c0]; cbn [v_to_e] in Ees.
    + injection Ees as Hbe Hnil. discriminate Hbe.
    + injection Ees as Hbe Hnil. discriminate Hbe.
    + destruct c0; cbn [vref_to_e] in Ees; injection Ees as Hbe Hnil; discriminate Hbe.
  - (* r_invoke_native *)
    subst ves.
    destruct vs as [| v vs'].
    + cbn [v_to_e_list List.app seq.cat] in Ees. injection Ees as Hbe Hnil. discriminate Hbe.
    + cbn [v_to_e_list List.app seq.cat] in Ees.
      destruct v as [a0 | b0 | c0]; cbn [v_to_e] in Ees.
      * injection Ees as Hbe Hnil. discriminate Hbe.
      * injection Ees as Hbe Hnil. discriminate Hbe.
      * destruct c0; cbn [vref_to_e] in Ees; injection Ees as Hbe Hnil; discriminate Hbe.
  - (* invoke_host_success *)
    subst ves.
    destruct vcs as [| v vs'].
    + cbn [v_to_e_list List.app seq.cat] in Ees. injection Ees as Hbe Hnil. discriminate Hbe.
    + cbn [v_to_e_list List.app seq.cat] in Ees.
      destruct v as [a0 | b0 | c0]; cbn [v_to_e] in Ees.
      * injection Ees as Hbe Hnil. discriminate Hbe.
      * injection Ees as Hbe Hnil. discriminate Hbe.
      * destruct c0; cbn [vref_to_e] in Ees; injection Ees as Hbe Hnil; discriminate Hbe.
  - (* invoke_host_diverge *)
    subst ves.
    destruct vcs as [| v vs'].
    + cbn [v_to_e_list List.app seq.cat] in Ees. injection Ees as Hbe Hnil. discriminate Hbe.
    + cbn [v_to_e_list List.app seq.cat] in Ees.
      destruct v as [a0 | b0 | c0]; cbn [v_to_e] in Ees.
      * injection Ees as Hbe Hnil. discriminate Hbe.
      * injection Ees as Hbe Hnil. discriminate Hbe.
      * destruct c0; cbn [vref_to_e] in Ees; injection Ees as Hbe Hnil; discriminate Hbe.
  - (* local_set *)
    destruct v as [a0 | b0 | c0]; cbn [v_to_e] in Ees.
    + injection Ees as Hbe Hnil. discriminate Hbe.
    + injection Ees as Hbe Hnil. discriminate Hbe.
    + destruct c0; cbn [vref_to_e] in Ees; injection Ees as Hbe Hnil; discriminate Hbe.
  - (* global_set *)
    destruct v as [a0 | b0 | c0]; cbn [v_to_e] in Ees.
    + injection Ees as Hbe Hnil. discriminate Hbe.
    + injection Ees as Hbe Hnil. discriminate Hbe.
    + destruct c0; cbn [vref_to_e] in Ees; injection Ees as Hbe Hnil; discriminate Hbe.
  - (* table_grow *)
    destruct tabinit; cbn [vref_to_e] in Ees; injection Ees as Hbe Hnil; discriminate Hbe.
  - (* table_grow failure *)
    destruct tabinit; cbn [vref_to_e] in Ees; injection Ees as Hbe Hnil; discriminate Hbe.
  - (* r_label *)
    destruct lh as [vs t0 | k vs nn es1 lh' es2].
    + (* LH_base *)
      cbn [lfill seq.cat List.app] in H0, H1.
      destruct vs as [| v vs'].
      * cbn [v_to_e_list List.app] in H0.
        destruct es as [| e es''].
        -- exfalso. destruct (step_focus _ _ _ _ _ _ _ _ H) as (b & r & a & Hf & _).
           cbn [focus] in Hf. discriminate Hf.
        -- cbn in H0. rewrite Ees in H0. injection H0 as He Hseq. subst e.
           destruct es'' as [| e' es''']; cbn in Hseq.
           ++ destruct (IHreduce body [] eq_refl) as (A & B & C & D).
              repeat split; auto.
              rewrite <- H1, D. cbn. rewrite <- Hseq. reflexivity.
           ++ destruct (IHreduce body (e' :: es''') eq_refl) as (A & B & C & D).
              repeat split; auto.
              rewrite <- H1, D. cbn. rewrite <- Hseq. reflexivity.
      * cbn in H0. rewrite Ees in H0.
        destruct v as [a | b | c]; cbn [v_to_e] in H0.
        -- injection H0 as Hhead _. discriminate Hhead.
        -- injection H0 as Hhead _. discriminate Hhead.
        -- destruct c; cbn [vref_to_e] in H0; injection H0 as Hhead _; discriminate Hhead.
    + (* LH_rec *)
      cbn [lfill seq.cat List.app] in H0.
      destruct vs as [| v vs'].
      * cbn in H0. rewrite Ees in H0. injection H0 as Hhead _. discriminate Hhead.
      * cbn in H0. rewrite Ees in H0.
        destruct v as [a | b | c]; cbn [v_to_e] in H0.
        -- injection H0 as Hhead _. discriminate Hhead.
        -- injection H0 as Hhead _. discriminate Hhead.
        -- destruct c; cbn [vref_to_e] in H0; injection H0 as Hhead _; discriminate Hhead.

Qed.
End LoopInv.

Section LoopStep.
Context {hfc : host_function_class} {memory : BlockUpdateMemory} {runtime : @host hfc memory}.

Lemma lfill_not_loop (body : list basic_instruction) i (hole : lholed i)
    (vs : list administrative_instruction) (jump : administrative_instruction) :
  const_list vs = true ->
  (jump = AI_basic BI_return \/ (exists a, jump = AI_return_invoke a) \/
     (exists j, jump = AI_basic (BI_br j))) ->
  [AI_basic (BI_loop (BT_valtype None) body)] <> lfill hole (vs ++ [jump]).
Proof.
  intros Hc Hj E.
  destruct hole as [vs0 t0 | k vs0 nn es1 lh' es2].
  - cbn in E.
    destruct vs0 as [| v vs0'].
    + cbn in E.
      destruct vs as [| v vs'].
      * cbn in E. injection E as Hh _.
        destruct Hj as [Hj | [Hj | Hj]].
        -- rewrite Hj in Hh. discriminate Hh.
        -- destruct Hj as (a & Hj). rewrite Hj in Hh. discriminate Hh.
        -- destruct Hj as (j & Hj). rewrite Hj in Hh. discriminate Hh.
      * cbn in E. injection E as Hv _.
        rewrite <- Hv in Hc. cbn [const_list List.forallb is_const e_to_v_opt e_to_vref_opt] in Hc. discriminate Hc.
    + cbn in E.
      destruct v as [a|b|c]; cbn [v_to_e] in E.
      -- injection E as Hh _. discriminate Hh.
      -- injection E as Hh _. discriminate Hh.
      -- destruct c as [t|a0|e0]; cbn [vref_to_e] in E; injection E as Hh _; discriminate Hh.
  - cbn in E.
    destruct vs0 as [| v vs0'].
    + cbn in E. injection E as Hh _. discriminate Hh.
    + cbn in E.
      destruct v as [a|b|c]; cbn [v_to_e] in E.
      -- injection E as Hh _. discriminate Hh.
      -- injection E as Hh _. discriminate Hh.
      -- destruct c as [t|a0|e0]; cbn [vref_to_e] in E; injection E as Hh _; discriminate Hh.
Qed.

Lemma lfill_not_herecode (body : list basic_instruction) (tail : list administrative_instruction)
    i (hole : lholed i) (vs : list administrative_instruction) (jump : administrative_instruction) :
  const_list vs = true ->
  (jump = AI_basic BI_return \/ (exists a, jump = AI_return_invoke a) \/
     (exists j, jump = AI_basic (BI_br j))) ->
  AI_label 0 [] [AI_basic (BI_loop (BT_valtype None) body)] :: tail <> lfill hole (vs ++ [jump]).
Proof.
  intros Hc Hj E.
  destruct hole as [vs0 t0 | k vs0 nn es1 lh' es2].
  - cbn in E.
    destruct vs0 as [| v vs0'].
    + cbn in E.
      destruct vs as [| v vs'].
      * cbn in E. injection E as Hh _.
        destruct Hj as [Hj | [Hj | Hj]].
        -- rewrite Hj in Hh. discriminate Hh.
        -- destruct Hj as (a & Hj). rewrite Hj in Hh. discriminate Hh.
        -- destruct Hj as (j & Hj). rewrite Hj in Hh. discriminate Hh.
      * cbn in E. injection E as Hv _.
        rewrite <- Hv in Hc. cbn [const_list List.forallb is_const e_to_v_opt e_to_vref_opt] in Hc. discriminate Hc.
    + cbn in E.
      destruct v as [a|b|c]; cbn [v_to_e] in E.
      -- injection E as Hh _. discriminate Hh.
      -- injection E as Hh _. discriminate Hh.
      -- destruct c as [t|a0|e0]; cbn [vref_to_e] in E; injection E as Hh _; discriminate Hh.
  - cbn in E.
    destruct vs0 as [| v vs0'].
    + cbn in E. injection E as Hnn Hes1 Hbody Hes2.
      exfalso.
      refine (lfill_not_loop body k lh' vs jump Hc Hj _).
      exact Hbody.
    + cbn in E.
      destruct v as [a|b|c]; cbn [v_to_e] in E.
      -- injection E as Hh _. discriminate Hh.
      -- injection E as Hh _. discriminate Hh.
      -- destruct c as [t|a0|e0]; cbn [vref_to_e] in E; injection E as Hh _; discriminate Hh.
Qed.

Lemma lfill_not_label2 (body : list basic_instruction) (tail : list administrative_instruction)
    i (hole : lholed i) (vs : list administrative_instruction) (jump : administrative_instruction) :
  const_list vs = true ->
  (jump = AI_basic BI_return \/ (exists a, jump = AI_return_invoke a) \/
     (exists j, jump = AI_basic (BI_br j))) ->
  [AI_label 1 [] (AI_label 0 [] [AI_basic (BI_loop (BT_valtype None) body)] :: tail)]
    <> lfill hole (vs ++ [jump]).
Proof.
  intros Hc Hj E.
  destruct hole as [vs0 t0 | k vs0 nn es1 lh' es2].
  - cbn in E.
    destruct vs0 as [| v vs0'].
    + cbn in E.
      destruct vs as [| v vs'].
      * cbn in E. injection E as Hh _.
        destruct Hj as [Hj | [Hj | Hj]].
        -- rewrite Hj in Hh. discriminate Hh.
        -- destruct Hj as (a & Hj). rewrite Hj in Hh. discriminate Hh.
        -- destruct Hj as (j & Hj). rewrite Hj in Hh. discriminate Hh.
      * cbn in E. injection E as Hv _.
        rewrite <- Hv in Hc. cbn [const_list List.forallb is_const e_to_v_opt e_to_vref_opt] in Hc. discriminate Hc.
    + cbn in E.
      destruct v as [a|b|c]; cbn [v_to_e] in E.
      -- injection E as Hh _. discriminate Hh.
      -- injection E as Hh _. discriminate Hh.
      -- destruct c as [t|a0|e0]; cbn [vref_to_e] in E; injection E as Hh _; discriminate Hh.
  - cbn in E.
    destruct vs0 as [| v vs0'].
    + cbn in E. injection E as Hnn Hes1 Hbody Hes2.
      exfalso.
      refine (lfill_not_herecode body tail k lh' vs jump Hc Hj _).
      exact Hbody.
    + cbn in E.
      destruct v as [a|b|c]; cbn [v_to_e] in E.
      -- injection E as Hh _. discriminate Hh.
      -- injection E as Hh _. discriminate Hh.
      -- destruct c as [t|a0|e0]; cbn [vref_to_e] in E; injection E as Hh _; discriminate Hh.
Qed.

Lemma loop_step (goal : state -> Prop) hs s caller inner (body : list basic_instruction) tail :
  finishes goal (running hs s caller inner
      (AI_label 0 [] [AI_label 0 [AI_basic (BI_loop (BT_valtype None) body)] (to_e_list body)] :: tail)) ->
  finishes goal (running hs s caller inner
      (AI_label 0 [] [AI_basic (BI_loop (BT_valtype None) body)] :: tail)).
Proof.
  intro Hnext.
  eapply (forced (KeccakContract.finishes goal) (KeccakContract.step goal))
    with (next := running hs s caller inner
      (AI_label 0 [] [AI_label 0 [AI_basic (BI_loop (BT_valtype None) body)] (to_e_list body)] :: tail)).
  - change (reduce hs s caller
        [AI_frame 1 inner [AI_label 1 []
            (AI_label 0 [] [AI_basic (BI_loop (BT_valtype None) body)] :: tail)]]
        hs s caller
        [AI_frame 1 inner [AI_label 1 []
            (AI_label 0 [] [AI_label 0 [AI_basic (BI_loop (BT_valtype None) body)] (to_e_list body)] :: tail)]]).
    apply wrapper_step.
    eapply r_label with (lh := LH_base [] tail)
        (es := [AI_label 0 [] [AI_basic (BI_loop (BT_valtype None) body)]])
        (es' := [AI_label 0 [] [AI_label 0 [AI_basic (BI_loop (BT_valtype None) body)] (to_e_list body)]])
        (les := AI_label 0 [] [AI_basic (BI_loop (BT_valtype None) body)] :: tail)
        (les' := AI_label 0 [] [AI_label 0 [AI_basic (BI_loop (BT_valtype None) body)] (to_e_list body)] :: tail).
    + eapply r_label with (lh := LH_rec [] 0 [] (LH_base [] []) [])
          (es := [AI_basic (BI_loop (BT_valtype None) body)])
          (es' := [AI_label 0 [AI_basic (BI_loop (BT_valtype None) body)] (to_e_list body)])
          (les := [AI_label 0 [] [AI_basic (BI_loop (BT_valtype None) body)]])
          (les' := [AI_label 0 [] [AI_label 0 [AI_basic (BI_loop (BT_valtype None) body)] (to_e_list body)]]).
      * eapply r_loop with (vs := []) (n := 0) (m := 0) (tb := BT_valtype None)
                           (t1s := []) (t2s := []) (es := body).
        cbn [expand]. reflexivity.
        reflexivity.
        reflexivity.
        reflexivity.
        reflexivity.
      * cbn. reflexivity.
      * cbn. reflexivity.
    + cbn. reflexivity.
    + cbn. reflexivity.
  - intros t Hred.
    destruct t as [[[hs' s'] caller'] es'].
    unfold reduce_tuple, running in Hred. cbn [fst snd] in Hred.
    destruct (step_focus _ _ _ _ _ _ _ _ Hred) as (b & redex & a & Hfoc & Hallowed).
    cbn [focus] in Hfoc. injection Hfoc as Hb Hredex Ha. subst b redex a.
    simpl in Hallowed.
    destruct Hallowed as [HL | HR].
    + destruct HL as (Hcaller & inner' & body' & Hred2 & Hes').
      destruct (step_focus _ _ _ _ _ _ _ _ Hred2) as (b2 & redex2 & a2 & Hfoc2 & Hallowed2).
      cbn [focus] in Hfoc2. injection Hfoc2 as Hb2 Hredex2 Ha2. subst b2 redex2 a2.
      simpl in Hallowed2.
      destruct Hallowed2 as [HL2 | HR2].
      * destruct HL2 as (body'' & Hred3 & Hes'').
        destruct (step_focus _ _ _ _ _ _ _ _ Hred3) as (b3 & redex3 & a3 & Hfoc3 & Hallowed3).
        cbn [focus] in Hfoc3. injection Hfoc3 as Hb3 Hredex3 Ha3. subst b3 redex3 a3.
        simpl in Hallowed3.
        destruct Hallowed3 as [HL3 | HR3].
        -- destruct HL3 as (body''' & Hred4 & Hes''').
           pose proof (reduce_loop_inv hs s inner body [] hs' s' inner' body''' Hred4) as Hinv.
           destruct Hinv as (E1 & E2 & E3 & E4).
           subst hs' s' inner' body'''.
           rewrite Hcaller. rewrite Hes'. rewrite Hes''. rewrite Hes'''. cbn. reflexivity.
        -- destruct HR3 as (Hs1 & Hs2 & Hs3 & HD).
           subst hs' s' inner'.
           destruct HD as [HD1 | HD2].
           ++ destruct HD1 as (Hc & _).
              cbn [const_list List.forallb is_const e_to_v_opt e_to_vref_opt] in Hc. discriminate Hc.
           ++ destruct HD2 as [Ht | Hbr].
              ** injection Ht as Hh. discriminate Hh.
              ** destruct Hbr as (i & hole & vs & Hc & Hl).
                 exfalso.
                 refine (lfill_not_loop body i hole vs (AI_basic (BI_br (N.of_nat i))) Hc _ Hl).
                 right; right; exists (N.of_nat i); reflexivity.
      * destruct HR2 as (Hs1 & Hs2 & Hs3 & HD).
        subst hs' s' inner'.
        destruct HD as [HD1 | HD2].
        -- destruct HD1 as (Hc & _).
           cbn [const_list List.forallb is_const e_to_v_opt e_to_vref_opt] in Hc. discriminate Hc.
        -- destruct HD2 as [Ht | Hbr].
           ++ injection Ht as Hh. discriminate Hh.
           ++ destruct Hbr as (i & hole & vs & Hc & Hl).
              exfalso.
              refine (lfill_not_herecode body tail i hole vs (AI_basic (BI_br (N.of_nat i))) Hc _ Hl).
              right; right; exists (N.of_nat i); reflexivity.
    + destruct HR as (Hs1 & Hs2 & Hs3 & HD).
      subst hs' s' caller'.
      destruct HD as [HD1 | HD2].
      -- destruct HD1 as (Hc & _).
         cbn [const_list List.forallb is_const e_to_v_opt e_to_vref_opt] in Hc. discriminate Hc.
      -- destruct HD2 as [Ht | Hbr].
         ++ injection Ht as Hh. discriminate Hh.
         ++ destruct Hbr as (i & hole & vs & jump & Hc & Hj & Hl).
            exfalso.
            refine (lfill_not_label2 body tail i hole vs jump Hc _ Hl).
            destruct Hj as [Hj | Hj]; [left; exact Hj | right; left; exact Hj].
  - exact Hnext.
Qed.
End LoopStep.

Section Main.
Context {hfc : host_function_class} {memory : BlockUpdateMemory} {runtime : @host hfc memory}.

Definition digest_goal (hs : host_state) (caller : frame) (s : store_record) (ma : memaddr)
    (p l q n r k : FieldEContract.I32.int) : state -> Prop :=
  fun final => exists t result,
    final = (hs, t, caller, v_to_e_list [KeccakContract.word result]) /\
    HashContract.digest_outcome ma p l q n r k s t result.

Lemma digest_correct_forall s inst a ma
    (HL : HashContract.digest_linked digest_module Keccak.keccak_module s inst a ma)
    hs caller p l q n r k :
  KeccakContract.finishes (digest_goal hs caller s ma p l q n r k)
    (hs, s, caller, v_to_e_list (List.map KeccakContract.word [p;l;q;n;r;k]) ++ [AI_invoke a]).
Proof.
  unfold HashContract.digest_linked in HL.
  destruct HL as (HL1 & ki & ka & HL2 & HMAP).
  unfold FieldEContract.linked in HL1.
  destruct HL1 as (_ & (imported & own & Efuncs & Himp & Hown) & E_mems & Hmem & Hexport).
  destruct Hexport as (exi & Hexp & Haddr).
  unfold FieldEContract.exported_as in Hexp.
  cbn [digest_module mod_exports] in Hexp.
  destruct Hexp as [Heq | Hin].
  2: destruct Hin.
  assert (Hd := f_equal (@modexp_desc) Heq). injection Hd as Hd. subst exi.
  assert (Hfi : FieldEContract.function_imports digest_module = [0%N]) by reflexivity.
  rewrite Hfi in Himp.
  inversion Himp as [| ty0 addr0 rt ra H0 Hrest]; subst.
  inversion Hrest; subst.
  assert (Hmf : mod_funcs digest_module = [digest_function]) by reflexivity.
  rewrite Hmf in Hown.
  inversion Hown as [| fn0 oaddr r1 r2 Hown0 Hrest2]; subst.
  inversion Hrest2; subst.
  rewrite Efuncs in Haddr. cbn in Haddr.
  injection Haddr as Haeq. subst a.
  assert (Hmimp : mod_imports digest_module = [FieldEContract.memory_import; HashContract.permute_import 0%N]) by reflexivity.
  rewrite Hmimp in HMAP. rewrite Hfi in HMAP.
  rewrite Efuncs in HMAP. cbn in HMAP.
  assert (Hka : addr0 = ka).
  { inversion HMAP as [| im ad r3 r4 Himp0 Hrest3]; subst.
    apply Himp0. reflexivity. }
  subst addr0.
  destruct H0 as (fnx & Hfnx & Hclx).
  cbn [mod_types digest_module] in Hclx.
  destruct Hown0 as (ty0 & Hty0 & Hfn0).
  cbn [modfunc_type digest_function mod_types digest_module] in Hty0.
  injection Hty0 as Hty0. subst ty0.
  (* open the native call *)
  eapply (Termination.native_call
            (KeccakContract.finishes (digest_goal hs caller s ma p l q n r k))
            (KeccakContract.step (digest_goal hs caller s ma p l q n r k)))
    with (args := List.map KeccakContract.word [p;l;q;n;r;k])
         (defaults := repeat (VAL_num (bitzero T_i32)) 6);
    [ exact Hfn0 | reflexivity | reflexivity | ].
  (* guard -2 *)
  assert (Hb1 : digest_body = Keccak.guard (-2) (zero digest_valid_expr) ++
                  (Keccak.guard (-1) digest_short_expr ++
                   (zero_state ++ digest_setup ++ [main_block] ++ post_loop_prefix ++ [tail_block] ++ digest_output))).
  { unfold digest_body, digest_guards. rewrite <- app_assoc. reflexivity. }
  rewrite Hb1.
  eapply (Keccak.guard_run (digest_goal hs caller s ma p l q n r k) hs s caller
            (Build_frame (List.map KeccakContract.word [p;l;q;n;r;k] ++
                         repeat (VAL_num (bitzero T_i32)) 6) inst)
            (repeat (VAL_num (bitzero T_i32)) 6) [p;l;q;n;r;k] (-2)
            (zero digest_valid_expr)
            (Keccak.guard (-1) digest_short_expr ++
             (zero_state ++ digest_setup ++ [main_block] ++ post_loop_prefix ++ [tail_block] ++ digest_output))
            (~ HashContract.digest_regions p l q n r k)
            (HashContract.digest_regions p l q n r k)).
  - reflexivity.
  - vm_compute. repeat split; lia.
  - cbn [eval zero].
    destruct (digest_valid_ok p l q n r k) as [[E V]|[E V]]; rewrite E; [right|left]; now split.
  - intro Hn. exists s, (I32.repr (-2)). split; [reflexivity|]. left. auto.
  - intro V.
    eapply (Keccak.guard_run (digest_goal hs caller s ma p l q n r k) hs s caller
              (Build_frame (List.map KeccakContract.word [p;l;q;n;r;k] ++
                           repeat (VAL_num (bitzero T_i32)) 6) inst)
              (repeat (VAL_num (bitzero T_i32)) 6) [p;l;q;n;r;k] (-1)
              digest_short_expr
              (zero_state ++ digest_setup ++ [main_block] ++ post_loop_prefix ++ [tail_block] ++ digest_output)
              (I32.unsigned n < 32 \/ I32.unsigned k < 400)%Z
              (~ (I32.unsigned n < 32 \/ I32.unsigned k < 400)%Z)).
    + reflexivity.
    + vm_compute. repeat split; lia.
    + exact (digest_short_ok p l q n r k).
    + intros Hs. exists s, (I32.repr (-1)). split; [reflexivity|]. right; left. auto.
    + intro Hns.
      destruct V as (VB1 & VB2 & VB3 & VD1 & VD2 & VD3).
      destruct VB3 as (_ & Hbound).
      rewrite <- zeros_eq_zero_state.
      assert (Htapp : forall a b : list basic_instruction,
                 to_e_list (a ++ b) = to_e_list a ++ to_e_list b).
      { intros; unfold to_e_list; rewrite map_app; reflexivity. }
      rewrite Htapp.
      destruct Hmem as (mem0 & Hms & Hmtype & Hmlen).
      eapply (zeros_run (digest_goal hs caller s ma p l q n r k) hs caller
                (Build_frame (map word [p;l;q;n;r;k] ++ repeat dz 6) inst)
                ma r
                (to_e_list (digest_setup ++ [main_block] ++ post_loop_prefix ++ [tail_block] ++ digest_output))).
      + cbn [lookup_N f_locs]. reflexivity.
      + cbn [inst_mems f_inst]. exact E_mems.
      + exact Hms.
      + unfold offset. rewrite Hmlen. lia.
      + intros t m' Ut Mt Tt Lt Y R.
        rewrite Htapp.
        eapply (digest_setup_run (digest_goal hs caller s ma p l q n r k) hs t caller inst p l q n r k
                   (to_e_list ([main_block] ++ post_loop_prefix ++ [tail_block] ++ digest_output))).
        change (finishes (digest_goal hs caller s ma p l q n r k)
          (running hs t caller
            (Build_frame (map word [p;l;q;n;r;k] ++
                          [word p; word l; word (I32.add r (I32.repr 200))] ++ repeat dz 3) inst)
            (AI_basic (BI_block (BT_valtype None) [BI_loop (BT_valtype None) loop_body]) ::
             to_e_list (post_loop_prefix ++ [tail_block] ++ digest_output)))).
        eapply block_step.
        eapply loop_step.
        Show.
Abort.
End Main.


