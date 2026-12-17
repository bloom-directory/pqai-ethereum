From Stdlib Require Import List ZArith Lia Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
Import ListNotations.
Module I32 := Wasm_int.Int32.
Module I64 := Wasm_int.Int64.
Module B8 := Integers.Byte.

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

(* The state is indexed by x + 5*y. All states constructed below have
   25 lanes, each represented by an unsigned 64-bit Wasm word. *)
Definition indices := seq 0 25.
Definition lane (a : list I64.int) i := nth i a I64.zero.
Definition decode (bs : list B8.int) :=
  List.map (fun i => I64.repr (join (firstn 8 (skipn (8*i) bs)))) indices.
Definition encode (a : list I64.int) :=
  flat_map (fun w => split 8 (I64.unsigned w)) a.

Definition rho := [0; 1; 62; 28; 27; 36; 44; 6; 55; 20; 3; 10; 43;
                   25; 39; 41; 45; 15; 21; 8; 18; 2; 61; 56; 14].
Definition rc : list Z := [
  0x0000000000000001; 0x0000000000008082; 0x800000000000808a; 0x8000000080008000;
  0x000000000000808b; 0x0000000080000001; 0x8000000080008081; 0x8000000000008009;
  0x000000000000008a; 0x0000000000000088; 0x0000000080008009; 0x000000008000000a;
  0x000000008000808b; 0x800000000000008b; 0x8000000000008089; 0x8000000000008003;
  0x8000000000008002; 0x8000000000000080; 0x000000000000800a; 0x800000008000000a;
  0x8000000080008081; 0x8000000000008080; 0x0000000080000001; 0x8000000080008008]%Z.

Definition parity a x :=
  fold_left I64.xor (List.map (fun y => lane a (x + 5*y)) (seq 0 5)) I64.zero.

(* Pi sends (x,y) to (y, 2*x + 3*y) modulo five. Read its inverse
   at destination (u,v) to avoid any in-place updates. *)
Definition source i :=
  let u := i mod 5 in let v := i / 5 in
  (u + 3*v) mod 5 + 5*u.

Definition linear (a : list I64.int) :=
  let c := List.map (parity a) (seq 0 5) in
  let theta := fun i =>
    I64.xor (lane a i)
      (I64.xor (lane c ((i + 4) mod 5)) (I64.rol (lane c ((i + 1) mod 5)) I64.one)) in
  List.map (fun j => let i := source j in
    I64.rol (theta i) (I64.repr (Z.of_nat (nth i rho 0)))) indices.

Definition round (a : list I64.int) (constant : Z) :=
  let b := linear a in
  let row := fun i n => lane b (5 * (i / 5) + (i + n) mod 5) in
  let chi := fun i => I64.xor (lane b i) (I64.and (I64.not (row i 1)) (row i 2)) in
  List.map (fun i => if Nat.eqb i 0 then I64.xor (chi i) (I64.repr constant)
                     else chi i) indices.

Definition permutation bs := encode (fold_left round rc (decode bs)).

(* Full output from the pinned Rust keccak_f on bytes 0 through 199.
   Compare unsigned bytes so this checks both ends of the wire format. *)
Example ascending_state :
  List.map B8.unsigned (permutation (List.map (fun i => B8.repr (Z.of_nat i)) (seq 0 200))) =
  List.map B8.unsigned (flat_map (split 8) ([
    0x122891f5dad57cfa; 0xb8f8e5a7dc762921; 0x8fac0f8c0275b75e; 0x47ee039674314535;
    0x17d4a86dcb8c962c; 0x0e7fa72ab5443cb0; 0xecafb6d16b31283e; 0xcc03923408bc5109;
    0xf862da941de5023b; 0x95b69d6ef2c49c08; 0x5523acb79ece1706; 0x24006e24fc78de1a;
    0x290b3e06b019dab2; 0xe3b8412eeb2fd1b4; 0x31adaa412cc7b654; 0x21e5baa94b44b7e4;
    0x79dc818e955c039d; 0xe41cc4bd51315d43; 0x7c3ea0fce4fd40c2; 0x0ddf350d367861ea;
    0x92ca0ba3f32cf32a; 0xa3896702c577ccdd; 0x6fc7c2e5dabca9de; 0x0fa18456f60f4159;
    0x070881d4e30fae16]%Z)).
Proof. vm_compute. reflexivity. Qed.

(* Buffer conditions and termination follow the field-e codec ABI. *)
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
  I32.unsigned input_len = 200%Z /\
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

Definition interface (label : string) (m : module) : Prop :=
  mod_imports m = [memory_import] /\
  mod_start m = None /\ mod_mems m = [] /\ mod_globals m = [] /\
  mod_tables m = [] /\ mod_datas m = [] /\ mod_elems m = [] /\
  exists i fn, exported_as label m i /\
    lookup_N (mod_funcs m) i = Some fn /\
    lookup_N (mod_types m) (modfunc_type fn) = Some signature.

Section Calls.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition linked (label : string) (m : module) (s : store_record) (inst : moduleinst)
    (a : funcaddr) (ma : memaddr) :=
  inst_types inst = mod_types m /\
  Forall2 (fun fn addr => exists ty,
    lookup_N (mod_types m) (modfunc_type fn) = Some ty /\
    lookup_N (s_funcs s) addr = Some (FC_func_native ty inst fn))
    (mod_funcs m) (inst_funcs inst) /\
  inst_mems inst = [ma] /\
  (exists mem, lookup_N (s_mems s) ma = Some mem /\
    meminst_type mem = limits4G /\ mem_length mem = (2^32)%N) /\
  exists i, exported_as label m i /\ lookup_N (inst_funcs inst) i = Some a.

(* Only the 200 bytes at out may differ between s and t. The input is read
   from the initial memory, permuted and encoded. *)
Definition written (ma : memaddr) (input out : I32.int) (s t : store_record) : Prop :=
  s_funcs t = s_funcs s /\ s_tables t = s_tables s /\ s_globals t = s_globals s /\
  s_elems t = s_elems s /\ s_datas t = s_datas s /\
  List.length (s_mems t) = List.length (s_mems s) /\
  (forall other, other <> ma -> lookup_N (s_mems t) other = lookup_N (s_mems s) other) /\
  exists before after bs,
    lookup_N (s_mems s) ma = Some before /\ lookup_N (s_mems t) ma = Some after /\
    meminst_type after = meminst_type before /\
    mem_length after = mem_length before /\
    read_bytes before (Z.to_N (I32.unsigned input)) 200 = Some bs /\
    List.length bs = 200 /\
    read_bytes after (Z.to_N (I32.unsigned out)) 200 = Some (permutation bs) /\
    forall x : N,
      (Z.of_N x < I32.unsigned out \/ I32.unsigned out + 200 <= Z.of_N x)%Z ->
      mem_lookup x (meminst_data after) = mem_lookup x (meminst_data before).

(* Invalid regions take precedence over a short output. Both leave the
   whole store unchanged. *)
Definition outcome (ma : memaddr) (input input_len out out_len scratch scratch_len : I32.int)
    (s t : store_record) (result : I32.int) : Prop :=
  let valid := regions input input_len out out_len scratch scratch_len in
  (~ valid /\ result = I32.repr (-2) /\ t = s) \/
  (valid /\ (I32.unsigned out_len < 200)%Z /\ result = I32.repr (-1) /\ t = s) \/
  (valid /\ (200 <= I32.unsigned out_len)%Z /\ result = I32.repr 200 /\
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

Definition permute (bytes : list Byte.byte) : Prop :=
  exists m, run_parse_module bytes = Some m /\ interface "keccak_permute" m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @correct hfc memory runtime "keccak_permute" m.
Definition accepted (bytes : list Byte.byte) := permute bytes.
