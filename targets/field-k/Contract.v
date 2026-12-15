From Stdlib Require Import List ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
Import ListNotations.
Module I64 := Wasm_int.Int64.

(* Bit i is the coefficient of X^i. Adding coefficients modulo two
   never increases the degree, so no polynomial reduction is needed. *)
Definition sum (x y : I64.int) :=
  I64.repr (Z.lxor (I64.unsigned x) (I64.unsigned y)).
Definition word (x : I64.int) := VAL_num (VAL_int64 x).
Definition signature := Tf [T_num T_i64; T_num T_i64] [T_num T_i64].

Definition interface (m : module) : Prop :=
  mod_imports m = [] /\ mod_start m = None /\
  mod_mems m = [] /\ mod_globals m = [] /\ mod_tables m = [] /\
  mod_datas m = [] /\ mod_elems m = [] /\
  exists index fn,
    mod_exports m = [Build_module_export (list_byte_of_string "k_add") (MED_func index)] /\
    lookup_N (mod_funcs m) index = Some fn /\
    lookup_N (mod_types m) (modfunc_type fn) = Some signature.

Section Calls.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition linked (m : module) (s : store_record) (inst : moduleinst) (a : funcaddr) :=
  inst_types inst = mod_types m /\
  Forall2 (fun fn addr => exists ty,
    lookup_N (mod_types m) (modfunc_type fn) = Some ty /\
    lookup_N (s_funcs s) addr = Some (FC_func_native ty inst fn))
    (mod_funcs m) (inst_funcs inst) /\
  exists i, In (Build_module_export (list_byte_of_string "k_add") (MED_func i))
               (mod_exports m) /\ lookup_N (inst_funcs inst) i = Some a.

Definition state := (host_state * store_record * frame * list administrative_instruction)%type.

(* A finite derivation must cover every successor. A stuck state other
   than the required terminal result cannot close a branch. *)
Inductive finishes (goal : state) : state -> Prop :=
| done : (forall t, ~ reduce_tuple goal t) -> finishes goal goal
| step : forall s, (exists t, reduce_tuple s t) ->
    (forall t, reduce_tuple s t -> finishes goal t) -> finishes goal s.

Definition correct (m : module) : Prop :=
  (exists s inst a, linked m s inst a) /\
  forall s inst a, linked m s inst a ->
  forall hs caller x y,
    finishes (hs, s, caller, v_to_e_list [word (sum x y)])
             (hs, s, caller, v_to_e_list [word x; word y] ++ [AI_invoke a]).
End Calls.

Definition add (bytes : list Byte.byte) : Prop :=
  exists m, run_parse_module bytes = Some m /\ interface m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @correct hfc memory runtime m.

Definition accepted := add.
