From Stdlib Require Import List ZArith Lia Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From Specs Require Import KeccakContract.
Import ListNotations.
Module I32 := Wasm_int.Int32.
Module B8 := Integers.Byte.

Definition rate : nat := 136.
Definition state_bytes : nat := 200.
Definition digest_bytes : nat := 32.
Definition min_scratch : Z := 400%Z.

(* Byte-wise XOR of a 136-byte block into the rate portion of a 200-byte state. *)
Fixpoint xor_prefix (block state : list B8.int) : list B8.int :=
  match block, state with
  | [], rest => rest
  | b :: bs, s :: ss => B8.xor b s :: xor_prefix bs ss
  | _ :: _, [] => []
  end.

Definition pad_block (tail : list B8.int) : list B8.int :=
  let n := List.length tail in
  if Nat.eqb n (rate - 1) then
    tail ++ [B8.repr 0x81]
  else
    tail ++ [B8.repr 0x01] ++ repeat B8.zero (rate - 2 - n) ++ [B8.repr 0x80].

(* Split an arbitrary message into 136-byte padded blocks, guarded by fuel. *)
Fixpoint blocks_aux (fuel : nat) (bs : list B8.int) : list (list B8.int) :=
  match fuel with
  | O => [pad_block bs]
  | S fuel' =>
      if Nat.ltb (List.length bs) rate then
        [pad_block bs]
      else
        firstn rate bs :: blocks_aux fuel' (skipn rate bs)
  end.

Definition absorb_blocks (bs : list B8.int) : list (list B8.int) :=
  blocks_aux (List.length bs) bs.

Definition absorb_step (state block : list B8.int) : list B8.int :=
  KeccakContract.permutation (xor_prefix block state).

Definition keccak_hash (bs : list B8.int) : list B8.int :=
  firstn digest_bytes (fold_left absorb_step (absorb_blocks bs) (repeat B8.zero state_bytes)).

(* Known Keccak-256 vectors from pinned leanVM crates/verifier/src/hash.rs
   across the 136-byte block boundary (lengths 0, 135, 136, 137). *)
Definition ascending (n : nat) : list B8.int :=
  List.map (fun i => B8.repr (Z.of_nat i)) (seq 0 n).

Example digest_empty :
  List.map B8.unsigned (keccak_hash []) =
  [0xc5; 0xd2; 0x46; 0x01; 0x86; 0xf7; 0x23; 0x3c;
   0x92; 0x7e; 0x7d; 0xb2; 0xdc; 0xc7; 0x03; 0xc0;
   0xe5; 0x00; 0xb6; 0x53; 0xca; 0x82; 0x27; 0x3b;
   0x7b; 0xfa; 0xd8; 0x04; 0x5d; 0x85; 0xa4; 0x70]%Z.
Proof. vm_compute. reflexivity. Qed.

Example digest_135 :
  List.map B8.unsigned (keccak_hash (ascending 135)) =
  [0xcb; 0xdf; 0xd9; 0xde; 0xe5; 0xfa; 0xad; 0x38;
   0x18; 0xd6; 0xb0; 0x6f; 0x95; 0xa2; 0x19; 0xfd;
   0x29; 0x0b; 0x0e; 0x17; 0x06; 0xf6; 0xa8; 0x2e;
   0x5a; 0x59; 0x5b; 0x9c; 0xe9; 0xfa; 0xca; 0x62]%Z.
Proof. vm_compute. reflexivity. Qed.

Example digest_136 :
  List.map B8.unsigned (keccak_hash (ascending 136)) =
  [0x7c; 0xe7; 0x59; 0xf1; 0xab; 0x7f; 0x9c; 0xe4;
   0x37; 0x71; 0x99; 0x70; 0xc2; 0x6b; 0x0a; 0x66;
   0xff; 0x11; 0xfe; 0x3e; 0x38; 0xe1; 0x7d; 0xf8;
   0x9c; 0xf5; 0xd2; 0x9c; 0x7d; 0x7f; 0x80; 0x7e]%Z.
Proof. vm_compute. reflexivity. Qed.

Example digest_137 :
  List.map B8.unsigned (keccak_hash (ascending 137)) =
  [0xac; 0x73; 0xd4; 0xfa; 0xe6; 0x8b; 0x84; 0x53;
   0xf7; 0x64; 0x00; 0x7c; 0x1a; 0x20; 0xce; 0x95;
   0x99; 0x41; 0x87; 0x86; 0x1f; 0x0c; 0x32; 0x27;
   0xa3; 0xa8; 0xe9; 0x9a; 0x73; 0xa3; 0xb1; 0xdb]%Z.
Proof. vm_compute. reflexivity. Qed.

Definition in_bounds (start len : I32.int) : Prop :=
  (I32.unsigned start mod 8 = 0 /\ I32.unsigned start + I32.unsigned len <= 2^32)%Z.

Definition disjoint (p m q n : I32.int) : Prop :=
  (I32.unsigned m = 0 \/ I32.unsigned n = 0 \/
   I32.unsigned p + I32.unsigned m <= I32.unsigned q \/
   I32.unsigned q + I32.unsigned n <= I32.unsigned p)%Z.

Definition regions (input input_len out out_len scratch scratch_len : I32.int) : Prop :=
  in_bounds input input_len /\ in_bounds out out_len /\ in_bounds scratch scratch_len /\
  disjoint input input_len out out_len /\
  disjoint input input_len scratch scratch_len /\
  disjoint out out_len scratch scratch_len.

Definition i32 := T_num T_i32.
Definition signature := Tf [i32; i32; i32; i32; i32; i32] [i32].
Definition word (x : I32.int) := VAL_num (VAL_int32 x).
Definition limits4G : memory_type := Build_limits 65536%N (Some 65536%N).

Definition exported_as (label : string) (m : module) i :=
  In (Build_module_export (list_byte_of_string label) (MED_func i)) (mod_exports m).

Definition memory_import := Build_module_import
  (list_byte_of_string "env") (list_byte_of_string "memory") (MID_mem limits4G).

Definition is_memory (imp : module_import) : bool :=
  match imp_desc imp with
  | MID_mem _ => true
  | _ => false
  end.

Definition function_imports (m : module) : list typeidx :=
  flat_map (fun imp =>
    match imp_desc imp with
    | MID_func ty => [ty]
    | _ => []
    end) (mod_imports m).

Definition keccak_permute_import ty := Build_module_import
  (list_byte_of_string "keccak") (list_byte_of_string "keccak_permute") (MID_func ty).

Definition interface_for (sig : function_type) (label : string) (m : module) : Prop :=
  List.filter is_memory (mod_imports m) = [memory_import] /\
  Forall (fun imp =>
    imp = memory_import \/
    exists ty fty, imp_desc imp = MID_func ty /\
      lookup_N (mod_types m) ty = Some fty) (mod_imports m) /\
  mod_start m = None /\ mod_mems m = [] /\ mod_globals m = [] /\
  mod_tables m = [] /\ mod_datas m = [] /\ mod_elems m = [] /\
  exists i, exported_as label m i /\
    exists ty,
      ((i < N.of_nat (List.length (function_imports m)))%N /\
       exists idx, lookup_N (function_imports m) i = Some idx /\
         lookup_N (mod_types m) idx = Some sig /\ ty = sig) \/
      (exists fn,
         lookup_N (mod_funcs m) (i - N.of_nat (List.length (function_imports m))) = Some fn /\
         lookup_N (mod_types m) (modfunc_type fn) = Some sig /\ ty = sig).

Section Calls.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition linked (label : string) (m : module) (s : store_record) (inst : moduleinst)
    (a : funcaddr) (ma : memaddr) :=
  inst_types inst = mod_types m /\
  List.length (inst_funcs inst) =
    List.length (function_imports m) + List.length (mod_funcs m) /\
  Forall2 (fun ty addr => exists fty cl,
    lookup_N (mod_types m) ty = Some fty /\
    lookup_N (s_funcs s) addr = Some cl /\
    cl_type cl = fty)
    (function_imports m) (firstn (List.length (function_imports m)) (inst_funcs inst)) /\
  Forall2 (fun fn addr => exists ty,
    lookup_N (mod_types m) (modfunc_type fn) = Some ty /\
    lookup_N (s_funcs s) addr = Some (FC_func_native ty inst fn))
    (mod_funcs m) (skipn (List.length (function_imports m)) (inst_funcs inst)) /\
  inst_mems inst = [ma] /\
  (exists mem, lookup_N (s_mems s) ma = Some mem /\
    meminst_type mem = limits4G /\ mem_length mem = (2^32)%N) /\
  exists i, exported_as label m i /\ lookup_N (inst_funcs inst) i = Some a.

(* Resolve keccak.keccak_permute to a linked Keccak instance sharing the same memory. *)
Definition digest_linked m km s inst a ma :=
  linked "hash_digest" m s inst a ma /\
  exists ki ka,
    KeccakContract.linked "keccak_permute" km s ki ka ma /\
    Forall2 (fun imp addr =>
      (imp_module imp = list_byte_of_string "keccak" ->
       exists i, In (Build_module_export (imp_name imp) (MED_func i)) (mod_exports km) /\
                 lookup_N (inst_funcs ki) i = Some addr) /\
      (imp_module imp = list_byte_of_string "keccak" /\
       imp_name imp = list_byte_of_string "keccak_permute" -> addr = ka))
      (List.filter (fun imp => negb (is_memory imp)) (mod_imports m))
      (firstn (List.length (function_imports m)) (inst_funcs inst)).

Definition in_region (x : N) (start len : I32.int) : Prop :=
  (I32.unsigned start <= Z.of_N x < I32.unsigned start + I32.unsigned len)%Z.

(* Only [out, out+32) and [scratch, scratch+scratch_len) may differ between s and t. *)
Definition written (ma : memaddr) (input input_len out scratch scratch_len : I32.int)
    (s t : store_record) : Prop :=
  s_funcs t = s_funcs s /\ s_tables t = s_tables s /\ s_globals t = s_globals s /\
  s_elems t = s_elems s /\ s_datas t = s_datas s /\
  List.length (s_mems t) = List.length (s_mems s) /\
  (forall other, other <> ma -> lookup_N (s_mems t) other = lookup_N (s_mems s) other) /\
  exists before after bs,
    lookup_N (s_mems s) ma = Some before /\ lookup_N (s_mems t) ma = Some after /\
    meminst_type after = meminst_type before /\
    mem_length after = mem_length before /\
    read_bytes before (Z.to_N (I32.unsigned input)) (Z.to_nat (I32.unsigned input_len)) = Some bs /\
    List.length bs = Z.to_nat (I32.unsigned input_len) /\
    read_bytes after (Z.to_N (I32.unsigned out)) digest_bytes = Some (keccak_hash bs) /\
    forall x : N,
      ~ ((I32.unsigned out <= Z.of_N x < I32.unsigned out + Z.of_nat digest_bytes)%Z) ->
      ~ in_region x scratch scratch_len ->
      mem_lookup x (meminst_data after) = mem_lookup x (meminst_data before).

(* Invalid regions take precedence over short output or short scratch.
   Both error paths leave the entire store unchanged. *)
Definition outcome (ma : memaddr) (input input_len out out_len scratch scratch_len : I32.int)
    (s t : store_record) (result : I32.int) : Prop :=
  let valid := regions input input_len out out_len scratch scratch_len in
  (~ valid /\ result = I32.repr (-2) /\ t = s) \/
  (valid /\ (I32.unsigned out_len < Z.of_nat digest_bytes \/
             I32.unsigned scratch_len < min_scratch)%Z /\
   result = I32.repr (-1) /\ t = s) \/
  (valid /\ (Z.of_nat digest_bytes <= I32.unsigned out_len)%Z /\
   (min_scratch <= I32.unsigned scratch_len)%Z /\
   result = I32.repr (Z.of_nat digest_bytes) /\
   written ma input input_len out scratch scratch_len s t).

Definition state := (host_state * store_record * frame * list administrative_instruction)%type.

Definition step (c c' : state) : Prop :=
  let '(hs, s, f, es) := c in
  let '(hs', s', f', es') := c' in
  reduce hs s f es hs' s' f' es'.

Inductive finishes (P : state -> Prop) : state -> Prop :=
  | done c : P c -> finishes P c
  | next c : (exists c', step c c') -> (forall c', step c c' -> finishes P c') -> finishes P c.

Definition digest_correct m km :=
  (exists s inst a ma, digest_linked m km s inst a ma) /\
  forall s inst a ma, digest_linked m km s inst a ma ->
  forall hs caller input input_len out out_len scratch scratch_len,
    finishes
      (fun final => exists t result,
        final = (hs, t, caller, v_to_e_list [word result]) /\
        outcome ma input input_len out out_len scratch scratch_len s t result)
      (hs, s, caller,
       v_to_e_list (List.map word [input; input_len; out; out_len; scratch; scratch_len]) ++
       [AI_invoke a]).
End Calls.

Definition digest (hash_bytes keccak_bytes : list Byte.byte) : Prop :=
  KeccakContract.permute keccak_bytes /\
  exists m km, run_parse_module hash_bytes = Some m /\ run_parse_module keccak_bytes = Some km /\
    interface_for signature "hash_digest" m /\
    (exists ty, In (keccak_permute_import ty) (mod_imports m) /\
                lookup_N (mod_types m) ty = Some KeccakContract.signature) /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @digest_correct hfc memory runtime m km.

Definition accepted (hash_bytes keccak_bytes : list Byte.byte) : Prop :=
  digest hash_bytes keccak_bytes.
