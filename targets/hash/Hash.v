From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From PQAI Require Import Steps Determinacy Termination ArtifactBytes.
From Specs Require Import HashContract KeccakContract.
Import ListNotations.
Local Open Scope list_scope.
From PQAI Require Import KeccakSteps KeccakGuards KeccakMemory KeccakOps KeccakRound KeccakIO.

(* The digest module, as assembled from targets/hash/hash.wat. *)
Definition i32c (z : Z) : basic_instruction := BI_const_num (VAL_int32 (I32.repr z)).
Definition i64c (z : Z) : basic_instruction := BI_const_num (VAL_int64 (I64.repr z)).
Definition load64 (off : N) := BI_load T_i64 None (Build_memarg off 3%N).
Definition store64 (off : N) := BI_store T_i64 None (Build_memarg off 3%N).

Definition digest_body : list basic_instruction := [
i32c (-2);
BI_local_get 0%N;
i32c (7);
BI_binop T_i32 (Binop_i BOI_and);
i32c (0);
BI_relop T_i32 (Relop_i ROI_eq);
BI_local_get 1%N;
i32c (0);
BI_relop T_i32 (Relop_i ROI_eq);
BI_local_get 0%N;
i32c (0);
BI_local_get 1%N;
BI_binop T_i32 (Binop_i BOI_sub);
BI_relop T_i32 (Relop_i (ROI_le SX_U));
BI_binop T_i32 (Binop_i BOI_or);
BI_binop T_i32 (Binop_i BOI_and);
BI_local_get 2%N;
i32c (7);
BI_binop T_i32 (Binop_i BOI_and);
i32c (0);
BI_relop T_i32 (Relop_i ROI_eq);
BI_local_get 3%N;
i32c (0);
BI_relop T_i32 (Relop_i ROI_eq);
BI_local_get 2%N;
i32c (0);
BI_local_get 3%N;
BI_binop T_i32 (Binop_i BOI_sub);
BI_relop T_i32 (Relop_i (ROI_le SX_U));
BI_binop T_i32 (Binop_i BOI_or);
BI_binop T_i32 (Binop_i BOI_and);
BI_binop T_i32 (Binop_i BOI_and);
BI_local_get 4%N;
i32c (7);
BI_binop T_i32 (Binop_i BOI_and);
i32c (0);
BI_relop T_i32 (Relop_i ROI_eq);
BI_local_get 5%N;
i32c (0);
BI_relop T_i32 (Relop_i ROI_eq);
BI_local_get 4%N;
i32c (0);
BI_local_get 5%N;
BI_binop T_i32 (Binop_i BOI_sub);
BI_relop T_i32 (Relop_i (ROI_le SX_U));
BI_binop T_i32 (Binop_i BOI_or);
BI_binop T_i32 (Binop_i BOI_and);
BI_binop T_i32 (Binop_i BOI_and);
BI_local_get 1%N;
i32c (0);
BI_relop T_i32 (Relop_i ROI_eq);
BI_local_get 3%N;
i32c (0);
BI_relop T_i32 (Relop_i ROI_eq);
BI_binop T_i32 (Binop_i BOI_or);
BI_local_get 0%N;
BI_local_get 2%N;
BI_relop T_i32 (Relop_i (ROI_le SX_U));
BI_local_get 1%N;
BI_local_get 2%N;
BI_local_get 0%N;
BI_binop T_i32 (Binop_i BOI_sub);
BI_relop T_i32 (Relop_i (ROI_le SX_U));
BI_binop T_i32 (Binop_i BOI_and);
BI_binop T_i32 (Binop_i BOI_or);
BI_local_get 2%N;
BI_local_get 0%N;
BI_relop T_i32 (Relop_i (ROI_le SX_U));
BI_local_get 3%N;
BI_local_get 0%N;
BI_local_get 2%N;
BI_binop T_i32 (Binop_i BOI_sub);
BI_relop T_i32 (Relop_i (ROI_le SX_U));
BI_binop T_i32 (Binop_i BOI_and);
BI_binop T_i32 (Binop_i BOI_or);
BI_binop T_i32 (Binop_i BOI_and);
BI_local_get 1%N;
i32c (0);
BI_relop T_i32 (Relop_i ROI_eq);
BI_local_get 5%N;
i32c (0);
BI_relop T_i32 (Relop_i ROI_eq);
BI_binop T_i32 (Binop_i BOI_or);
BI_local_get 0%N;
BI_local_get 4%N;
BI_relop T_i32 (Relop_i (ROI_le SX_U));
BI_local_get 1%N;
BI_local_get 4%N;
BI_local_get 0%N;
BI_binop T_i32 (Binop_i BOI_sub);
BI_relop T_i32 (Relop_i (ROI_le SX_U));
BI_binop T_i32 (Binop_i BOI_and);
BI_binop T_i32 (Binop_i BOI_or);
BI_local_get 4%N;
BI_local_get 0%N;
BI_relop T_i32 (Relop_i (ROI_le SX_U));
BI_local_get 5%N;
BI_local_get 0%N;
BI_local_get 4%N;
BI_binop T_i32 (Binop_i BOI_sub);
BI_relop T_i32 (Relop_i (ROI_le SX_U));
BI_binop T_i32 (Binop_i BOI_and);
BI_binop T_i32 (Binop_i BOI_or);
BI_binop T_i32 (Binop_i BOI_and);
BI_local_get 3%N;
i32c (0);
BI_relop T_i32 (Relop_i ROI_eq);
BI_local_get 5%N;
i32c (0);
BI_relop T_i32 (Relop_i ROI_eq);
BI_binop T_i32 (Binop_i BOI_or);
BI_local_get 2%N;
BI_local_get 4%N;
BI_relop T_i32 (Relop_i (ROI_le SX_U));
BI_local_get 3%N;
BI_local_get 4%N;
BI_local_get 2%N;
BI_binop T_i32 (Binop_i BOI_sub);
BI_relop T_i32 (Relop_i (ROI_le SX_U));
BI_binop T_i32 (Binop_i BOI_and);
BI_binop T_i32 (Binop_i BOI_or);
BI_local_get 4%N;
BI_local_get 2%N;
BI_relop T_i32 (Relop_i (ROI_le SX_U));
BI_local_get 5%N;
BI_local_get 2%N;
BI_local_get 4%N;
BI_binop T_i32 (Binop_i BOI_sub);
BI_relop T_i32 (Relop_i (ROI_le SX_U));
BI_binop T_i32 (Binop_i BOI_and);
BI_binop T_i32 (Binop_i BOI_or);
BI_binop T_i32 (Binop_i BOI_and);
i32c (0);
BI_relop T_i32 (Relop_i ROI_eq);
BI_br_if 0%N;
BI_drop;
i32c (-1);
BI_local_get 3%N;
i32c (32);
BI_relop T_i32 (Relop_i (ROI_lt SX_U));
BI_local_get 5%N;
i32c (400);
BI_relop T_i32 (Relop_i (ROI_lt SX_U));
BI_binop T_i32 (Binop_i BOI_or);
BI_br_if 0%N;
BI_drop;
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
store64 192;
BI_local_get 0%N;
BI_local_set 6%N;
BI_local_get 1%N;
BI_local_set 7%N;
BI_local_get 4%N;
i32c (200);
BI_binop T_i32 (Binop_i BOI_add);
BI_local_set 8%N;
BI_block (BT_valtype None) [    BI_loop (BT_valtype None) [      BI_local_get 7%N;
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
    ]
  ];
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
BI_local_set 10%N;
BI_block (BT_valtype None) [    BI_loop (BT_valtype None) [      BI_local_get 9%N;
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
    ]
  ];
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

Definition digest_function :=
  Build_module_func 0%N (repeat (T_num T_i32) 6) digest_body.

Definition digest_module :=
  Build_module [FieldEContract.signature] [digest_function] [] [] [] [] [] None
    [FieldEContract.memory_import; HashContract.permute_import 0%N]
    [Build_module_export (list_byte_of_string "hash_digest") (MED_func 1%N)].

Lemma module_parses : run_parse_module hash_bytes = Some digest_module.
Proof. vm_compute. reflexivity. Qed.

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

From PQAI Require Keccak.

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
