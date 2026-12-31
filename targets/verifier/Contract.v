From Stdlib Require Import List ZArith Strings.Ascii Strings.Byte Strings.String Numbers.DecimalString.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From Specs Require FieldEContract ProtocolContract.
Import ListNotations.
Local Open Scope list_scope.
Module F := FieldEContract.
Module P := ProtocolContract.

Definition octets := list F.B8.int.
Definition u32 (n : nat) := F.split 4 (Z.of_nat n).
Definition u64 (x : F.I64.int) := F.split 8 (F.I64.unsigned x).
Definition vector {A} (emit : A -> octets) (xs : list A) :=
  u32 (List.length xs) ++ flat_map emit xs.
Fixpoint ascii_bytes (s : string) : octets :=
  match s with
  | EmptyString => []
  | String c rest => F.B8.repr (Z.of_nat (nat_of_ascii c)) :: ascii_bytes rest
  end.
Definition reject name := F.B8.repr 1 :: ascii_bytes name.

(* The test harness checks these two lengths before Bytecode::new.
   The continuation receives only correctly framed inputs. *)
Definition framed (program_len : nat) (public_input : octets) (next : octets) :=
  if negb (Nat.eqb (program_len mod 8) 0) then reject "BytecodeLength"
  else if Nat.eqb (List.length public_input) 32 then next
  else reject "PublicInputLength".

(* Only verifier_abi emits tag 2. Passing this check does not verify a proof. *)
Definition descriptor program_len public_input proof_len :=
  framed program_len public_input
    (F.B8.repr 2 :: (u32 (program_len / 8) ++ public_input ++ u32 proof_len)).

(* Wire format for the later checked execution stage, in tests/src/execution.rs
   order. Every vector carries a u32 count. A result fitting signed i32
   necessarily has fewer than 2^32 elements in each nonempty-width vector. *)
Record Digest := { d0 : F.I64.int; d1 : F.I64.int; d2 : F.I64.int; d3 : F.I64.int }.
Definition digest_bytes d := u64 (d0 d) ++ u64 (d1 d) ++ u64 (d2 d) ++ u64 (d3 d).
Record Path := { leaf_index : F.I64.int; leaf : list F.I64.int; siblings : list Digest }.
Definition path_bytes p :=
  u64 (leaf_index p) ++ vector u64 (leaf p) ++ vector digest_bytes (siblings p).
Record Read := { scalars : list F.E; openings : list (list Path) }.
Record Summary := {
  log_memory : F.I32.int; table_rows : list F.I64.int; log_inv_rate : F.I32.int;
  bytecode_point : list F.E; keccak_start : F.I32.int; keccak_end : F.I32.int;
  reads : Read
}.
Definition word32 x := F.split 4 (F.I32.unsigned x).
Definition summary_bytes s :=
  F.B8.repr 0 :: (word32 (log_memory s) ++ vector u64 (table_rows s) ++
  word32 (log_inv_rate s) ++ vector F.encode (bytecode_point s) ++
  word32 (keccak_start s) ++ word32 (keccak_end s) ++
  vector F.encode (scalars (reads s)) ++ vector (vector path_bytes) (openings (reads s))).

Inductive VerifierError :=
| MultilinearSize
| NotPowerOfTwo
| ProofExhausted
| GrindingNonce
| MerkleRootMismatch
| ProofNotConsumed
| GkrLayer (layer : nat)
| BusCountZero
| BytecodeShare
| BytecodeValue
| TableSumcheckTerminal
| AnnouncedTableSizes
| WhirShape
| QueryCountLadder
| WhirFinalQuery
| WhirTerminal
| WhirNoTerminalLevel
| KeccakProduct
| KeccakLayer
| KeccakOpening
| AnnouncedHighLimb
| PcsInverseRate
| CommittedSize
| StackedClaims
| BytecodeShape.
Definition error_name (e : VerifierError) : string :=
  match e with
  | MultilinearSize => "MultilinearSize"
  | NotPowerOfTwo => "NotPowerOfTwo"
  | ProofExhausted => "ProofExhausted"
  | GrindingNonce => "GrindingNonce"
  | MerkleRootMismatch => "MerkleRootMismatch"
  | ProofNotConsumed => "ProofNotConsumed"
  | GkrLayer n => ("GkrLayer(" ++ NilZero.string_of_uint (Nat.to_uint n) ++ ")")%string
  | BusCountZero => "BusCountZero"
  | BytecodeShare => "BytecodeShare"
  | BytecodeValue => "BytecodeValue"
  | TableSumcheckTerminal => "TableSumcheckTerminal"
  | AnnouncedTableSizes => "AnnouncedTableSizes"
  | WhirShape => "WhirShape"
  | QueryCountLadder => "QueryCountLadder"
  | WhirFinalQuery => "WhirFinalQuery"
  | WhirTerminal => "WhirTerminal"
  | WhirNoTerminalLevel => "WhirNoTerminalLevel"
  | KeccakProduct => "KeccakProduct"
  | KeccakLayer => "KeccakLayer"
  | KeccakOpening => "KeccakOpening"
  | AnnouncedHighLimb => "AnnouncedHighLimb"
  | PcsInverseRate => "PcsInverseRate"
  | CommittedSize => "CommittedSize"
  | StackedClaims => "StackedClaims"
  | BytecodeShape => "BytecodeShape"
  end.
Definition checked_bytes (answer : Summary + VerifierError) :=
  match answer with inl s => summary_bytes s | inr e => reject (error_name e) end.

Example bytecode_first : descriptor 7 [] 0 = reject "BytecodeLength".
Proof. reflexivity. Qed.
Example public_short : List.length (descriptor 8 (repeat (F.B8.repr 0) 31) 0) = 18.
Proof. reflexivity. Qed.
Example ordered_frame :
  let bs := List.map (fun i => F.B8.repr (Z.of_nat i)) (seq 0 32) in
  List.map F.B8.unsigned (descriptor 16 bs 9) =
    [2;2;0;0;0]%Z ++ List.map Z.of_nat (seq 0 32) ++ [9;0;0;0]%Z.
Proof. vm_compute. reflexivity. Qed.
Example layer_name : error_name (GkrLayer 12) = "GkrLayer(12)"%string.
Proof. vm_compute. reflexivity. Qed.

(* Golden bytes from tests/src/execution.rs::encode on a synthetic Summary.
   The first opening has no paths. The second has a leaf and one sibling. *)
Local Open Scope Z_scope.
Example nested_summary :
  let w := F.I64.repr in
  let d := Build_Digest (w 0x0706050403020100) (w 0x0f0e0d0c0b0a0908)
                        (w 0x1716151413121110) (w 0x1f1e1d1c1b1a1918) in
  let path := Build_Path (w 14) [w 15] [d] in
  let e := fun a b c => F.Build_E (w a) (w b) (w c) in
  let s := Build_Summary (F.I32.repr 17) (List.map w [258;3;4;5;6;7]%Z)
    (F.I32.repr 2) [e 8 9 10] F.I32.zero F.I32.one
    (Build_Read [e 11 12 13] [[];[path]]) in
  List.map F.B8.unsigned (checked_bytes (inl s)) =
   [0;17;0;0;0;6;0;0;0;2;1;0;0;0;0;0;
    0;3;0;0;0;0;0;0;0;4;0;0;0;0;0;0;
    0;5;0;0;0;0;0;0;0;6;0;0;0;0;0;0;
    0;7;0;0;0;0;0;0;0;2;0;0;0;1;0;0;
    0;8;0;0;0;0;0;0;0;9;0;0;0;0;0;0;
    0;10;0;0;0;0;0;0;0;0;0;0;0;1;0;0;
    0;1;0;0;0;11;0;0;0;0;0;0;0;12;0;0;
    0;0;0;0;0;13;0;0;0;0;0;0;0;2;0;0;
    0;0;0;0;0;1;0;0;0;14;0;0;0;0;0;0;
    0;1;0;0;0;15;0;0;0;0;0;0;0;1;0;0;
    0;0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;
    15;16;17;18;19;20;21;22;23;24;25;26;27;28;29;30;
    31]%Z.
Proof. vm_compute. reflexivity. Qed.

Local Close Scope Z_scope.

Definition regions (b bl u ul p pl q n r k : F.I32.int) :=
  F.in_bounds b bl /\ F.in_bounds u ul /\ F.in_bounds p pl /\
  F.in_bounds q n /\ F.in_bounds r k /\
  F.disjoint b bl u ul /\ F.disjoint b bl p pl /\ F.disjoint b bl q n /\ F.disjoint b bl r k /\
  F.disjoint u ul p pl /\ F.disjoint u ul q n /\ F.disjoint u ul r k /\
  F.disjoint p pl q n /\ F.disjoint p pl r k /\ F.disjoint q n r k.

Definition signature := Tf (repeat F.i32 10) [F.i32].
Definition provider name label ty :=
  Build_module_import (list_byte_of_string name) (list_byte_of_string label) (MID_func ty).
Definition parameters_import := provider "protocol" "protocol_parameters".
Definition codec_import := provider "field-e" "e_codec".

(* Later milestones can add other typed imports. This obligation cannot
   assume any particular behavior of those functions. *)
Definition allowed i := i = F.memory_import \/ exists ty, imp_desc i = MID_func ty /\
  (i = parameters_import ty \/ i = codec_import ty \/
   In (imp_module i) (List.map list_byte_of_string
     ["bus"; "bytecode"; "hash"; "keccak-gkr"; "layout"; "stacked-opening"; "transcript"]%string)).
Definition interface (m : module) :=
  Forall allowed (mod_imports m) /\
  List.length (List.filter F.is_memory (mod_imports m)) = 1 /\
  (exists ty, In (parameters_import ty) (mod_imports m) /\ lookup_N (mod_types m) ty = Some P.signature) /\
  (exists ty, In (codec_import ty) (mod_imports m) /\ lookup_N (mod_types m) ty = Some F.signature) /\
  mod_start m = None /\ mod_mems m = [] /\ mod_globals m = [] /\
  mod_tables m = [] /\ mod_datas m = [] /\ mod_elems m = [] /\
  exists own fn,
    F.exported_as "verifier_abi" m (N.of_nat (List.length (F.function_imports m)) + own)%N /\
    lookup_N (mod_funcs m) own = Some fn /\
    lookup_N (mod_types m) (modfunc_type fn) = Some signature.

Section Calls.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition linked m pm em s inst a ma :=
  F.linked "verifier_abi" m s inst a ma /\
  exists pi pa ei ea,
    P.linked "protocol_parameters" pm s pi pa ma /\
    F.linked "e_codec" em s ei ea ma /\
    Forall2 (fun imp addr =>
      (imp_module imp = list_byte_of_string "protocol" -> addr = pa) /\
      (imp_module imp = list_byte_of_string "field-e" -> addr = ea))
      (List.filter (fun imp => negb (F.is_memory imp)) (mod_imports m))
      (firstn (List.length (F.function_imports m)) (inst_funcs inst)).

(* The exact prefix is writable. Everything else, including unused output
   capacity, all inputs and the entire scratch buffer, is preserved. *)
Definition written (ma : memaddr) (q : F.I32.int) (answer : octets) (s t : store_record) :=
  s_funcs t = s_funcs s /\ s_tables t = s_tables s /\ s_globals t = s_globals s /\
  s_elems t = s_elems s /\ s_datas t = s_datas s /\
  List.length (s_mems t) = List.length (s_mems s) /\
  (forall other, other <> ma -> lookup_N (s_mems t) other = lookup_N (s_mems s) other) /\
  exists before after,
    lookup_N (s_mems s) ma = Some before /\ lookup_N (s_mems t) ma = Some after /\
    meminst_type after = meminst_type before /\ mem_length after = mem_length before /\
    read_bytes after (Z.to_N (F.I32.unsigned q)) (List.length answer) = Some answer /\
    forall x : N,
      (Z.of_N x < F.I32.unsigned q \/
       F.I32.unsigned q + Z.of_nat (List.length answer) <= Z.of_N x)%Z ->
      mem_lookup x (meminst_data after) = mem_lookup x (meminst_data before).

Definition deliver ma q n answer s t result :=
  let size := Z.of_nat (List.length answer) in
  let fits := (size <= F.I32.unsigned n /\ size < 2^31)%Z in
  (~ fits /\ result = F.I32.repr (-1) /\ t = s) \/
  (fits /\ result = F.I32.repr size /\ written ma q answer s t).

Definition outcome ma b bl u ul p pl q n r k s t result :=
  let valid := regions b bl u ul p pl q n r k in
  (~ valid /\ result = F.I32.repr (-2) /\ t = s) \/
  (valid /\ exists m bs,
    lookup_N (s_mems s) ma = Some m /\
    read_bytes m (Z.to_N (F.I32.unsigned u)) (Z.to_nat (F.I32.unsigned ul)) = Some bs /\
    List.length bs = Z.to_nat (F.I32.unsigned ul) /\
    deliver ma q n (descriptor (Z.to_nat (F.I32.unsigned bl)) bs
      (Z.to_nat (F.I32.unsigned pl))) s t result).

Definition correct m pm em :=
  (exists s inst a ma, linked m pm em s inst a ma) /\
  forall s inst a ma, linked m pm em s inst a ma ->
  forall hs caller b bl u ul p pl q n r k,
    F.finishes
      (fun final => exists t result,
        final = (hs, t, caller, v_to_e_list [F.word result]) /\
        outcome ma b bl u ul p pl q n r k s t result)
      (hs, s, caller,
       v_to_e_list (List.map F.word [b;bl;u;ul;p;pl;q;n;r;k]) ++ [AI_invoke a]).
End Calls.

Definition abi (verifier_bytes protocol_bytes e_bytes : list Byte.byte) : Prop :=
  P.parameters protocol_bytes /\ F.codec e_bytes /\
  exists m pm em, run_parse_module verifier_bytes = Some m /\
    run_parse_module protocol_bytes = Some pm /\ run_parse_module e_bytes = Some em /\
    interface m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @correct hfc memory runtime m pm em.
Definition accepted := abi.
