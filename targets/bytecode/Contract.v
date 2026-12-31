From Stdlib Require Import List NArith ZArith Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From Specs Require ProtocolContract HashContract.
Import ListNotations.
Local Open Scope list_scope.
Module P := ProtocolContract.
Module H := HashContract.

(* 2^BUS_BITS and 2^MAX_LOG_BYTECODE of the pinned layout.rs. *)
Definition slots := 16%nat.
Definition max_instructions := (2 ^ 30)%Z.

(* The flag word of a KECCAK. Bits 3 to 12 are the write modes: the state, its
   first two cells and the eight placed writes. Exactly one of them is set, and
   no bit from 13 on. Bit 1, the odd output layout, needs the state. Bit 2, the
   value slots, excludes bit 0, the odd input layout. *)
Definition keccak_flags_are_valid (word : Z) : bool :=
  let flag := Z.testbit word in
  let modes := List.filter flag [3;4;5;6;7;8;9;10;11;12]%Z in
  (Z.ltb word (2 ^ 13) && Nat.eqb (List.length modes) 1 &&
   negb (flag 1%Z && negb (flag 3%Z)) && negb (flag 2%Z && flag 0%Z))%bool.

(* The sixteen slots of one instruction: three zeros, the opcode 2^k of table
   k, then the operands. An underscore is a free operand, any 64-bit word. Every
   unused slot is zero. *)
Definition instruction (row : list Z) : bool :=
  match row with
  | [0;0;0;  1; _;_;_; 0;0;0;0;0;0;0;0;0]         (* XOR *)
  | [0;0;0;  2; _;_;_; 0;0;0;0;0;0;0;0;0]         (* MUL *)
  | [0;0;0;  4; _;_;_;_; 0;0;0;0;0;0;0;0]         (* SET *)
  | [0;0;0;  8; _;_;_; 0;0; 0;0;0;0;0;0;0]        (* DEREF of a cell, *)
  | [0;0;0;  8; _;_;_; 1;0; 0;0;0;0;0;0;0]        (* of pc *)
  | [0;0;0;  8; _;_;_; 0;1; 0;0;0;0;0;0;0]        (* or of fp *)
  | [0;0;0; 16; _;_;_; 0;0;0;0;0;0;0;0;0] => true (* JUMP *)
  | [0;0;0; 32; _;_;_;_;_;_;_;_;_;_; flags; 0] => keccak_flags_are_valid flags
  | _ => false
  end%Z.

(* A program lists slot 0 of every instruction, then slot 1 of every
   instruction, and so on: slot s of instruction pc is word s * n + pc. The
   number n of instructions is a power of two, so it is not zero. The bound on n
   is Rust's. No input reaches it: 2^24 instructions take 2^31 bytes, and a
   32-bit length cannot express the 2^32 bytes of 2^25. *)
Definition program (words : list Z) : bool :=
  let n := (List.length words / slots)%nat in
  let row pc := List.map (fun s => nth (s * n + pc)%nat words 0%Z) (seq 0 slots) in
  (Nat.eqb n (2 ^ Nat.log2 n) && Nat.eqb (List.length words) (slots * n) &&
   Z.leb (Z.of_nat n) max_instructions && forallb (fun pc => instruction (row pc)) (seq 0 n))%bool.

(* The input holds little-endian 64-bit words. The answer is one byte: 0 for the
   encoding of a program, 1 for the error BytecodeShape. *)
Definition decode (bs : list P.B8.int) : list Z :=
  List.map (P.field bs) (seq 0 (List.length bs / 8)).
Definition response (bs : list P.B8.int) : P.B8.int :=
  P.B8.repr (if program (decode bs) then 0 else 1).

Example legal_flags :
  List.filter keccak_flags_are_valid (List.map Z.of_nat (seq 0 (2 ^ 14))) =
  [8;9;10;11;12;14]%Z ++ flat_map (fun mode => [mode; mode + 1; mode + 4]%Z)
    [16;32;64;128;256;512;1024;2048;4096]%Z.
Proof. vm_compute. reflexivity. Qed.
Example legal_opcodes :
  let accepted flags := List.filter
    (fun op => instruction [0;0;0;op;5;6;7;0;0;0;0;0;0;0;flags;0]%Z)
    (List.map Z.of_nat (seq 0 71)) in
  accepted 0%Z = [1;2;4;8;16]%Z /\ accepted 8%Z = [32]%Z.
Proof. vm_compute. auto. Qed.

Definition stack (rows : list (list Z)) : list Z :=
  flat_map (fun s => List.map (fun row => nth s row 0%Z) rows) (seq 0 slots).
Definition xor := [0;0;0;1;5;6;7;0;0;0;0;0;0;0;0;0]%Z.
Definition keccak := [0;0;0;32;5;6;7;8;9;10;11;12;13;14;8;0]%Z.
Example sizes :
  List.filter (fun n => program (stack (repeat xor n))) (seq 0 41) = [1;2;4;8;16;32].
Proof. vm_compute. reflexivity. Qed.
Example no_further_word :
  List.filter (fun k => program (stack [xor; keccak] ++ repeat 0%Z k)) (seq 0 33) = [0].
Proof. vm_compute. reflexivity. Qed.

(* Three inputs, with every word below 256: a program, the same words
   instruction by instruction, and no word at all. *)
Example answers :
  let bytes := flat_map (fun word => P.B8.repr word :: repeat P.B8.zero 7) in
  List.map (fun words => P.B8.unsigned (response (bytes words)))
    [stack [xor; keccak]; xor ++ keccak; []] = [0; 1; 1]%Z.
Proof. vm_compute. reflexivity. Qed.

Definition regions (input input_len out out_len scratch scratch_len : P.I32.int) : Prop :=
  (P.I32.unsigned input_len mod 8 = 0)%Z /\
  P.in_bounds input input_len /\ P.in_bounds out out_len /\ P.in_bounds scratch scratch_len /\
  P.disjoint input input_len out out_len /\
  P.disjoint input input_len scratch scratch_len /\
  P.disjoint out out_len scratch scratch_len.

(* Function imports come before the module's own functions in the index space. *)
Definition function_import (i : module_import) : list typeidx :=
  match imp_desc i with MID_func ty => [ty] | _ => [] end.
Definition function_imports (m : module) := flat_map function_import (mod_imports m).
Definition is_memory (i : module_import) : bool :=
  match imp_desc i with MID_mem _ => true | _ => false end.

Definition parameters_import ty := Build_module_import
  (list_byte_of_string "protocol") (list_byte_of_string "protocol_parameters") (MID_func ty).

(* The later bytecode milestones import functions from hash and multilinear.
   They have arbitrary typed behavior for the shape obligation. *)
Definition allowed (m : module) (i : module_import) :=
  i = P.memory_import \/
  exists ty, imp_desc i = MID_func ty /\
    ((i = parameters_import ty /\ lookup_N (mod_types m) ty = Some P.signature) \/
     imp_module i = list_byte_of_string "hash" \/
     imp_module i = list_byte_of_string "multilinear").

Definition interface (m : module) :=
  Forall (allowed m) (mod_imports m) /\
  List.length (List.filter is_memory (mod_imports m)) = 1 /\
  (exists ty, In (parameters_import ty) (mod_imports m)) /\
  mod_start m = None /\ mod_mems m = [] /\ mod_globals m = [] /\
  mod_tables m = [] /\ mod_datas m = [] /\ mod_elems m = [] /\
  exists own fn,
    P.exported_as "bytecode_shape" m (N.of_nat (List.length (function_imports m)) + own)%N /\
    lookup_N (mod_funcs m) own = Some fn /\
    lookup_N (mod_types m) (modfunc_type fn) = Some P.signature.

Section Calls.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* Adapted from the field-e and hash contracts. a is the exported function
   and ma the shared 4 GiB memory. Every import from protocol resolves to the
   provider's export in the same store. *)
Definition linked m pm s inst a ma :=
  inst_types inst = mod_types m /\
  (exists imported own, inst_funcs inst = imported ++ own /\
    Forall2 (fun ty addr => exists fn,
      lookup_N (s_funcs s) addr = Some fn /\
      lookup_N (mod_types m) ty = Some (cl_type fn))
      (function_imports m) imported /\
    Forall2 (fun fn addr => exists ty,
      lookup_N (mod_types m) (modfunc_type fn) = Some ty /\
      lookup_N (s_funcs s) addr = Some (FC_func_native ty inst fn))
      (mod_funcs m) own /\
    exists pi pa, P.linked "protocol_parameters" pm s pi pa ma /\
      Forall2 (fun imp addr => imp_module imp = list_byte_of_string "protocol" -> addr = pa)
        (List.filter (fun imp => negb (is_memory imp)) (mod_imports m)) imported) /\
  inst_mems inst = [ma] /\
  (exists mem, lookup_N (s_mems s) ma = Some mem /\
    meminst_type mem = P.limits4G /\ mem_length mem = (2^32)%N) /\
  exists i, P.exported_as "bytecode_shape" m i /\ lookup_N (inst_funcs inst) i = Some a.

(* The input is read from the initial memory. Only the byte at out may differ
   between s and t, and it holds the answer. *)
Definition written (ma : memaddr) (input input_len out : P.I32.int) (s t : store_record) : Prop :=
  s_funcs t = s_funcs s /\ s_tables t = s_tables s /\ s_globals t = s_globals s /\
  s_elems t = s_elems s /\ s_datas t = s_datas s /\
  List.length (s_mems t) = List.length (s_mems s) /\
  (forall other, other <> ma -> lookup_N (s_mems t) other = lookup_N (s_mems s) other) /\
  exists before after bs,
    let len := Z.to_nat (P.I32.unsigned input_len) in
    lookup_N (s_mems s) ma = Some before /\ lookup_N (s_mems t) ma = Some after /\
    meminst_type after = meminst_type before /\
    mem_length after = mem_length before /\
    read_bytes before (Z.to_N (P.I32.unsigned input)) len = Some bs /\ List.length bs = len /\
    forall x : N, mem_lookup x (meminst_data after) =
      if N.eqb x (Z.to_N (P.I32.unsigned out)) then Some (response bs)
      else mem_lookup x (meminst_data before).

(* Invalid regions take precedence over an empty output. Both leave the whole
   store unchanged. A rejected program is an ordinary answer. *)
Definition outcome (ma : memaddr) (input input_len out out_len scratch scratch_len : P.I32.int)
    (s t : store_record) (result : P.I32.int) : Prop :=
  let valid := regions input input_len out out_len scratch scratch_len in
  (~ valid /\ result = P.I32.repr (-2) /\ t = s) \/
  (valid /\ P.I32.unsigned out_len = 0%Z /\ result = P.I32.repr (-1) /\ t = s) \/
  (valid /\ (0 < P.I32.unsigned out_len)%Z /\ result = P.I32.repr 1 /\
   written ma input input_len out s t).

Definition correct m pm :=
  (exists s inst a ma, linked m pm s inst a ma) /\
  forall s inst a ma, linked m pm s inst a ma ->
  forall hs caller input input_len out out_len scratch scratch_len,
    P.finishes
      (fun final => exists t result,
        final = (hs, t, caller, v_to_e_list [P.word result]) /\
        outcome ma input input_len out out_len scratch scratch_len s t result)
      (hs, s, caller,
       v_to_e_list (List.map P.word [input; input_len; out; out_len; scratch; scratch_len]) ++
       [AI_invoke a]).
End Calls.

Definition shape (bytecode_bytes protocol_bytes : list Byte.byte) : Prop :=
  P.parameters protocol_bytes /\
  exists m pm, run_parse_module bytecode_bytes = Some m /\
    run_parse_module protocol_bytes = Some pm /\
    interface m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @correct hfc memory runtime m pm.

(* bytecode.prepare hashes a program to the value that every transcript of it
   starts from, the Fiat-Shamir IV of the pinned Rust. The string is the tag of
   the protocol, nine bytes, then the input as it is: Rust writes every word
   little-endian, and the input holds the words like that. Any other list of
   words gives the byte 1 for BytecodeShape, as above. *)
Definition tag : list P.B8.int := List.map P.B8.repr P.tag.
Definition prepared (bs : list P.B8.int) : list P.B8.int :=
  if program (decode bs) then H.keccak_hash (tag ++ bs) else [P.B8.repr 1].

(* The digest was obtained from the pinned Bytecode::new. *)
Definition prepared_words (words : list Z) : list Z :=
  List.map P.B8.unsigned
    (prepared (flat_map (fun word => P.B8.repr word :: repeat P.B8.zero 7) words)).
Example known_iv :
  prepared_words (stack [xor; keccak]) =
  [0x8b; 0xe4; 0x03; 0xfa; 0x81; 0xb3; 0x26; 0x99;
   0x18; 0xb9; 0xda; 0xfb; 0xf5; 0xaa; 0xb4; 0x3b;
   0x20; 0xd3; 0x1a; 0xeb; 0x9c; 0x46; 0x7b; 0x5e;
   0x9d; 0xf0; 0x2d; 0x95; 0x9e; 0xcd; 0xc5; 0x2e]%Z.
Proof. vm_compute. reflexivity. Qed.
Example no_program_no_iv :
  List.map prepared_words [xor ++ keccak; []] = [[1]; [1]]%Z.
Proof. vm_compute. reflexivity. Qed.

(* hash.digest reads one string that starts at a multiple of eight. With the tag
   in front, the input has to move by nine bytes. So scratch has room for the
   whole string and for the scratch of hash.digest. The sum is taken in Z and
   may pass 2^32. Then no scratch is large enough. *)
Definition prepare_room (input_len out_len scratch_len : P.I32.int) : Prop :=
  (Z.of_nat H.digest_bytes <= P.I32.unsigned out_len /\
   H.min_scratch + Z.of_nat (List.length tag) + P.I32.unsigned input_len <=
     P.I32.unsigned scratch_len)%Z.

Definition digest_import ty := Build_module_import
  (list_byte_of_string "hash") (list_byte_of_string "hash_digest") (MID_func ty).

(* The interface of bytecode.shape with a second export. hash_digest is required
   and is the only import from hash. *)
Definition prepare_interface (m : module) :=
  interface m /\
  (exists ty, In (digest_import ty) (mod_imports m)) /\
  (forall i, In i (mod_imports m) -> imp_module i = list_byte_of_string "hash" ->
    exists ty, i = digest_import ty /\ lookup_N (mod_types m) ty = Some P.signature) /\
  exists own fn,
    P.exported_as "bytecode_prepare" m (N.of_nat (List.length (function_imports m)) + own)%N /\
    lookup_N (mod_funcs m) own = Some fn /\
    lookup_N (mod_types m) (modfunc_type fn) = Some P.signature.

Section Preparation.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* The instance is linked as for bytecode.shape, so that theorem covers a call
   of its own bytecode_shape. H.digest_linked checks the hash module and
   resolves its imports from keccak. Every import from hash resolves to its
   export ha in the same store and memory, in function-index order. a is the
   exported bytecode_prepare. *)
Definition prepare_linked m pm hm km s inst a ma :=
  (exists shape_addr, linked m pm s inst shape_addr ma) /\
  (exists hi ha, H.digest_linked hm km s hi ha ma /\
    Forall2 (fun imp addr => imp_module imp = list_byte_of_string "hash" -> addr = ha)
      (List.filter (fun imp => negb (is_memory imp)) (mod_imports m))
      (firstn (List.length (function_imports m)) (inst_funcs inst))) /\
  exists i, P.exported_as "bytecode_prepare" m i /\ lookup_N (inst_funcs inst) i = Some a.

(* The input is read from the initial memory. The result counts the bytes of the
   answer. Only those bytes at out, and scratch, may differ between s and t. *)
Definition prepare_written (ma : memaddr)
    (input input_len out scratch scratch_len : P.I32.int)
    (s t : store_record) (result : P.I32.int) : Prop :=
  s_funcs t = s_funcs s /\ s_tables t = s_tables s /\ s_globals t = s_globals s /\
  s_elems t = s_elems s /\ s_datas t = s_datas s /\
  List.length (s_mems t) = List.length (s_mems s) /\
  (forall other, other <> ma -> lookup_N (s_mems t) other = lookup_N (s_mems s) other) /\
  exists before after bs,
    let len := Z.to_nat (P.I32.unsigned input_len) in
    let answer := prepared bs in
    lookup_N (s_mems s) ma = Some before /\ lookup_N (s_mems t) ma = Some after /\
    meminst_type after = meminst_type before /\
    mem_length after = mem_length before /\
    read_bytes before (Z.to_N (P.I32.unsigned input)) len = Some bs /\ List.length bs = len /\
    result = P.I32.repr (Z.of_nat (List.length answer)) /\
    read_bytes after (Z.to_N (P.I32.unsigned out)) (List.length answer) = Some answer /\
    forall x : N,
      ~ (P.I32.unsigned out <= Z.of_N x <
         P.I32.unsigned out + Z.of_nat (List.length answer))%Z ->
      ~ H.in_region x scratch scratch_len ->
      mem_lookup x (meminst_data after) = mem_lookup x (meminst_data before).

(* The regions of bytecode.shape. Invalid regions take precedence over too
   little room, and both over the program. Neither changes the store. *)
Definition prepare_outcome (ma : memaddr)
    (input input_len out out_len scratch scratch_len : P.I32.int)
    (s t : store_record) (result : P.I32.int) : Prop :=
  let valid := regions input input_len out out_len scratch scratch_len in
  let room := prepare_room input_len out_len scratch_len in
  (~ valid /\ result = P.I32.repr (-2) /\ t = s) \/
  (valid /\ ~ room /\ result = P.I32.repr (-1) /\ t = s) \/
  (valid /\ room /\ prepare_written ma input input_len out scratch scratch_len s t result).

Definition prepare_correct m pm hm km :=
  (exists s inst a ma, prepare_linked m pm hm km s inst a ma) /\
  forall s inst a ma, prepare_linked m pm hm km s inst a ma ->
  forall hs caller input input_len out out_len scratch scratch_len,
    P.finishes
      (fun final => exists t result,
        final = (hs, t, caller, v_to_e_list [P.word result]) /\
        prepare_outcome ma input input_len out out_len scratch scratch_len s t result)
      (hs, s, caller,
       v_to_e_list (List.map P.word [input; input_len; out; out_len; scratch; scratch_len]) ++
       [AI_invoke a]).
End Preparation.

Definition prepare
    (bytecode_bytes protocol_bytes hash_bytes keccak_bytes : list Byte.byte) : Prop :=
  shape bytecode_bytes protocol_bytes /\ H.digest hash_bytes keccak_bytes /\
  exists m pm hm km,
    run_parse_module bytecode_bytes = Some m /\ run_parse_module protocol_bytes = Some pm /\
    run_parse_module hash_bytes = Some hm /\ run_parse_module keccak_bytes = Some km /\
    prepare_interface m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @prepare_correct hfc memory runtime m pm hm km.

(* No milestone here uses e_bytes or k_bytes. The replay compiles the proofs of
   the providers, which name them, so this target has to bind them. *)
Definition accepted
    (bytecode_bytes protocol_bytes hash_bytes e_bytes keccak_bytes k_bytes : list Byte.byte) :=
  shape bytecode_bytes protocol_bytes /\
  prepare bytecode_bytes protocol_bytes hash_bytes keccak_bytes.
