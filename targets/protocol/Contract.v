From Stdlib Require Import List NArith ZArith Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
Import ListNotations.
Module I32 := Wasm_int.Int32.
Module B8 := Integers.Byte.
Fixpoint join (bs : list B8.int) : Z :=
  match bs with
  | [] => 0%Z
  | b :: rest => (B8.unsigned b + 256 * join rest)%Z
  end.

(* Fixed-width unsigned input. The six table fields are log bounds, not
   the raw row counts consumed by layout construction. *)
Definition field (bs : list B8.int) (i : nat) :=
  join (firstn 8 (skipn (8*i) bs)).
Definition flag (low high x : Z) :=
  if (Z.leb low x && Z.leb x high)%bool then 1%Z else 0%Z.

Definition tag := [108;101;97;110;118;109;45;118;49]%Z. (* leanvm-v1 *)
Definition bus_bits := 4%Z.
Definition table_ids := [0;1;2;3;4;5]%Z. (* XOR, MUL, SET, DEREF, JUMP, KECCAK *)
Definition header := tag ++ [bus_bits; Z.of_nat (List.length table_ids)].
Definition report (read : nat -> Z) : list Z :=
  header ++
  [flag 1 30 (read 0); flag 16 30 (read 1); flag 1 4 (read 2);
   flag 0 30 (read 3); flag 0 512 (read 4)] ++
  table_ids ++ [0;0]%Z ++
  List.map (fun op => flag 0 30 (read (5 + Z.to_nat op))) table_ids ++ [0;0]%Z.
Definition response bs := List.map B8.repr (report (field bs)).

Example upper_bounds :
  report (fun i => nth i [30;30;4;30;512;30;30;30;30;30;30]%Z 0%Z) =
  header ++ [1;1;1;1;1;0;1;2;3;4;5;0;0;1;1;1;1;1;1;0;0]%Z.
Proof. reflexivity. Qed.
Example mixed_bounds :
  report (fun i => nth i [0;15;5;31;513;0;31;30;32;1;18446744073709551615]%Z 0%Z) =
  header ++ [0;0;0;0;0;0;1;2;3;4;5;0;0;1;0;1;0;1;0;0;0]%Z.
Proof. reflexivity. Qed.

(* An end-state property alone cannot rule out using an unchecked
   dimension as an address or shift count. Track the provenance of the
   operand stack (top first) for this small, straight-line validator.
   Only unmodified ABI pointers may be used for memory access. *)
Inductive origin := InputPtr | OutputPtr | Data.
Fixpoint fixed_access (code : list basic_instruction) (stack : list origin) : bool :=
  match code with
  | [] => true
  | BI_local_get j :: tail =>
      let src := if N.eqb j 0 then InputPtr else if N.eqb j 2 then OutputPtr else Data in
      fixed_access tail (src :: stack)
  | BI_const_num _ :: tail => fixed_access tail (Data :: stack)
  | BI_relop _ _ :: tail
  | BI_binop _ (Binop_i (BOI_and | BOI_or | BOI_xor | BOI_add | BOI_sub)) :: tail =>
      match stack with
      | _ :: _ :: rest => fixed_access tail (Data :: rest)
      | _ => false
      end
  | BI_drop :: tail | BI_br_if 0%N :: tail =>
      match stack with
      | _ :: rest => fixed_access tail rest
      | _ => false
      end
  | BI_load T_i64 None arg :: tail =>
      match stack with
      | InputPtr :: rest =>
          N.leb (memarg_offset arg) 80 && fixed_access tail (Data :: rest)
      | _ => false
      end
  | BI_store ty size arg :: tail =>
      match stack with
      | _ :: OutputPtr :: rest =>
          let fits := match ty, size with
                      | T_i32, Some Tp_i8 => N.leb (memarg_offset arg) 31
                      | T_i32, None => N.leb (memarg_offset arg) 28
                      | T_i64, None => N.leb (memarg_offset arg) 24
                      | _, _ => false
                      end in
          fits && fixed_access tail rest
      | _ => false
      end
  | _ => false
  end.

Example fixed_comparison :
  fixed_access [BI_local_get 2%N; BI_local_get 0%N;
    BI_load T_i64 None (Build_memarg 80%N 3%N);
    BI_const_num (VAL_int64 (Wasm_int.Int64.repr 30));
    BI_relop T_i64 (Relop_i (ROI_le SX_U));
    BI_store T_i32 (Some Tp_i8) (Build_memarg 29%N 0%N)] [] = true.
Proof. reflexivity. Qed.
Example no_computed_address :
  fixed_access [BI_local_get 0%N; BI_local_get 1%N;
    BI_binop T_i32 (Binop_i BOI_add);
    BI_load T_i64 None (Build_memarg 0%N 3%N)] [] = false.
Proof. reflexivity. Qed.
Example no_shift :
  fixed_access [BI_binop T_i64 (Binop_i BOI_shl)] [Data; Data] = false.
Proof. reflexivity. Qed.
Example no_growth : fixed_access [BI_memory_grow] [Data] = false.
Proof. reflexivity. Qed.

(* Buffer conditions, store preservation and universal termination follow
   the keccak.permute contract with distinct input and result sizes. *)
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
  I32.unsigned input_len = 88%Z /\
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
  (forall i fn, exported_as label m i -> lookup_N (mod_funcs m) i = Some fn ->
    fixed_access (modfunc_body fn) [] = true) /\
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

(* Only the 32 bytes at out may differ between s and t. The input is read
   from the initial memory, checked and reported. *)
Definition written (ma : memaddr) (input out : I32.int) (s t : store_record) : Prop :=
  s_funcs t = s_funcs s /\ s_tables t = s_tables s /\ s_globals t = s_globals s /\
  s_elems t = s_elems s /\ s_datas t = s_datas s /\
  List.length (s_mems t) = List.length (s_mems s) /\
  (forall other, other <> ma -> lookup_N (s_mems t) other = lookup_N (s_mems s) other) /\
  exists before after bs,
    lookup_N (s_mems s) ma = Some before /\ lookup_N (s_mems t) ma = Some after /\
    meminst_type after = meminst_type before /\
    mem_length after = mem_length before /\
    read_bytes before (Z.to_N (I32.unsigned input)) 88 = Some bs /\
    List.length bs = 88 /\
    read_bytes after (Z.to_N (I32.unsigned out)) 32 = Some (response bs) /\
    forall x : N,
      (Z.of_N x < I32.unsigned out \/ I32.unsigned out + 32 <= Z.of_N x)%Z ->
      mem_lookup x (meminst_data after) = mem_lookup x (meminst_data before).

(* Invalid regions take precedence over a short output. Both leave the
   whole store unchanged. *)
Definition outcome (ma : memaddr) (input input_len out out_len scratch scratch_len : I32.int)
    (s t : store_record) (result : I32.int) : Prop :=
  let valid := regions input input_len out out_len scratch scratch_len in
  (~ valid /\ result = I32.repr (-2) /\ t = s) \/
  (valid /\ (I32.unsigned out_len < 32)%Z /\ result = I32.repr (-1) /\ t = s) \/
  (valid /\ (32 <= I32.unsigned out_len)%Z /\ result = I32.repr 32 /\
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

Definition parameters (bytes : list Byte.byte) : Prop :=
  exists m, run_parse_module bytes = Some m /\ interface "protocol_parameters" m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @correct hfc memory runtime "protocol_parameters" m.
Definition accepted (bytes : list Byte.byte) := parameters bytes.
