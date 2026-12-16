From Stdlib Require Import List ZArith Lia Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
Import ListNotations.
Module I32 := Wasm_int.Int32.
Module I64 := Wasm_int.Int64.
Module B8 := Integers.Byte.

(* An element c0 + c1 y + c2 y^2 of K[y] / (y^3 + y + 1). Every triple of
   64-bit patterns is an element, so decoding 24 bytes cannot be rejected. *)
Record E := { c0 : I64.int; c1 : I64.int; c2 : I64.int }.

(* The low n bytes of z, least significant first, and their value. *)
Fixpoint split (n : nat) (z : Z) : list B8.int :=
  match n with
  | O => []
  | S n => B8.repr z :: split n (z / 256)
  end.
Fixpoint join (bs : list B8.int) : Z :=
  match bs with
  | [] => 0%Z
  | b :: rest => (B8.unsigned b + 256 * join rest)%Z
  end.

Definition encode (e : E) : list B8.int :=
  split 8 (I64.unsigned (c0 e)) ++ split 8 (I64.unsigned (c1 e)) ++
  split 8 (I64.unsigned (c2 e)).
Definition limb (bs : list B8.int) (i : nat) : I64.int :=
  I64.repr (join (firstn 8 (skipn (8 * i) bs))).
Definition decode (bs : list B8.int) : option E :=
  if Nat.eqb (List.length bs) 24
  then Some {| c0 := limb bs 0; c1 := limb bs 1; c2 := limb bs 2 |}
  else None.

(* These pin byte order and limb order, which the composed export cannot
   show. Bytes 0, 1, ..., 23 are the limbs written below. *)
Definition ascending := List.map (fun n => B8.repr (Z.of_nat n)) (seq 0 24).
Definition ordered :=
  {| c0 := I64.repr 0x0706050403020100; c1 := I64.repr 0x0f0e0d0c0b0a0908;
     c2 := I64.repr 0x1716151413121110 |}.
Example encode_order : List.map B8.unsigned (encode ordered) = List.map B8.unsigned ascending.
Proof. vm_compute. reflexivity. Qed.
Example decode_order :
  option_map (fun e => (I64.unsigned (c0 e), I64.unsigned (c1 e), I64.unsigned (c2 e)))
    (decode ascending) =
  Some (0x0706050403020100, 0x0f0e0d0c0b0a0908, 0x1716151413121110)%Z.
Proof. vm_compute. reflexivity. Qed.

(* Offsets and lengths are unsigned. Z does not wrap, so the exclusive end
   may equal 2^32 and cannot overflow. *)
Definition in_bounds (start len : I32.int) : Prop :=
  (I32.unsigned start mod 8 = 0 /\ I32.unsigned start + I32.unsigned len <= 2^32)%Z.
(* No address lies in both regions. An empty region contains no address. *)
Definition disjoint (p m q n : I32.int) : Prop :=
  (I32.unsigned m = 0 \/ I32.unsigned n = 0 \/
   I32.unsigned p + I32.unsigned m <= I32.unsigned q \/
   I32.unsigned q + I32.unsigned n <= I32.unsigned p)%Z.
Definition regions (input input_len out out_len scratch scratch_len : I32.int) : Prop :=
  I32.unsigned input_len = 24%Z /\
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

(* Function imports come before the module's own functions in the index space. *)
Definition function_import (i : module_import) : list typeidx :=
  match imp_desc i with MID_func ty => [ty] | _ => [] end.
Definition function_imports (m : module) := flat_map function_import (mod_imports m).

(* The shared memory is imported exactly once. Later milestones may import
   functions from field-k and add their own types, functions and exports. *)
Definition memory_import := Build_module_import
  (list_byte_of_string "env") (list_byte_of_string "memory") (MID_mem limits4G).
Definition permitted_import (i : module_import) : Prop :=
  i = memory_import \/
  imp_module i = list_byte_of_string "field-k" /\ exists ty, imp_desc i = MID_func ty.
Definition is_memory (i : module_import) : bool :=
  match imp_desc i with MID_mem _ => true | _ => false end.

Definition interface (label : string) (m : module) : Prop :=
  Forall permitted_import (mod_imports m) /\
  List.length (List.filter is_memory (mod_imports m)) = 1 /\
  mod_start m = None /\ mod_mems m = [] /\ mod_globals m = [] /\
  mod_tables m = [] /\ mod_datas m = [] /\ mod_elems m = [] /\
  exists own fn,
    exported_as label m (N.of_nat (List.length (function_imports m)) + own)%N /\
    lookup_N (mod_funcs m) own = Some fn /\
    lookup_N (mod_types m) (modfunc_type fn) = Some signature.

Section Calls.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* a is the exported function and ma the shared 4 GiB memory. Imported
   functions have their declared types and otherwise arbitrary behaviour. *)
Definition linked (label : string) (m : module) (s : store_record) (inst : moduleinst)
    (a : funcaddr) (ma : memaddr) :=
  inst_types inst = mod_types m /\
  (exists imported own, inst_funcs inst = imported ++ own /\
    Forall2 (fun ty addr => exists fn,
      lookup_N (s_funcs s) addr = Some fn /\
      lookup_N (mod_types m) ty = Some (cl_type fn))
      (function_imports m) imported /\
    Forall2 (fun fn addr => exists ty,
      lookup_N (mod_types m) (modfunc_type fn) = Some ty /\
      lookup_N (s_funcs s) addr = Some (FC_func_native ty inst fn))
      (mod_funcs m) own) /\
  inst_mems inst = [ma] /\
  (exists mem, lookup_N (s_mems s) ma = Some mem /\
    meminst_type mem = limits4G /\ mem_length mem = (2^32)%N) /\
  exists i, exported_as label m i /\ lookup_N (inst_funcs inst) i = Some a.

(* Only the 24 bytes at out may differ between s and t. The input is read
   from the initial memory, decoded and encoded again. *)
Definition written (ma : memaddr) (input out : I32.int) (s t : store_record) : Prop :=
  s_funcs t = s_funcs s /\ s_tables t = s_tables s /\ s_globals t = s_globals s /\
  s_elems t = s_elems s /\ s_datas t = s_datas s /\
  List.length (s_mems t) = List.length (s_mems s) /\
  (forall other, other <> ma -> lookup_N (s_mems t) other = lookup_N (s_mems s) other) /\
  exists before after bs e,
    lookup_N (s_mems s) ma = Some before /\ lookup_N (s_mems t) ma = Some after /\
    meminst_type after = meminst_type before /\
    mem_length after = mem_length before /\
    read_bytes before (Z.to_N (I32.unsigned input)) 24 = Some bs /\
    decode bs = Some e /\
    read_bytes after (Z.to_N (I32.unsigned out)) 24 = Some (encode e) /\
    forall x : N,
      (Z.of_N x < I32.unsigned out \/ I32.unsigned out + 24 <= Z.of_N x)%Z ->
      mem_lookup x (meminst_data after) = mem_lookup x (meminst_data before).

(* Invalid regions take precedence over a short output. Both leave the
   whole store unchanged. *)
Definition outcome (ma : memaddr) (input input_len out out_len scratch scratch_len : I32.int)
    (s t : store_record) (result : I32.int) : Prop :=
  let valid := regions input input_len out out_len scratch scratch_len in
  (~ valid /\ result = I32.repr (-2) /\ t = s) \/
  (valid /\ (I32.unsigned out_len < 24)%Z /\ result = I32.repr (-1) /\ t = s) \/
  (valid /\ (24 <= I32.unsigned out_len)%Z /\ result = I32.repr 24 /\
   written ma input out s t).

Definition state := (host_state * store_record * frame * list administrative_instruction)%type.

(* A finite derivation must cover every successor. A state with no
   successor closes a branch only when it satisfies the goal. *)
Inductive finishes (goal : state -> Prop) : state -> Prop :=
| done : forall s, goal s -> (forall t, ~ reduce_tuple s t) -> finishes goal s
| step : forall s, (exists t, reduce_tuple s t) ->
    (forall t, reduce_tuple s t -> finishes goal t) -> finishes goal s.

Definition correct (label : string) (m : module) : Prop :=
  (exists s inst a ma, linked label m s inst a ma) /\
  forall s inst a ma, linked label m s inst a ma ->
  forall hs caller input input_len out out_len scratch scratch_len,
    finishes
      (fun final => exists t result,
        final = (hs, t, caller, v_to_e_list [word result]) /\
        outcome ma input input_len out out_len scratch scratch_len s t result)
      (hs, s, caller,
       v_to_e_list [word input; word input_len; word out; word out_len;
                    word scratch; word scratch_len] ++ [AI_invoke a]).
End Calls.

Definition codec (bytes : list Byte.byte) : Prop :=
  exists m, run_parse_module bytes = Some m /\ interface "e_codec" m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @correct hfc memory runtime "e_codec" m.
Definition accepted (bytes : list Byte.byte) := codec bytes.
