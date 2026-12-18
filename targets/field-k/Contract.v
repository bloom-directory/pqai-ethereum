From Stdlib Require Import List ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
Import ListNotations.
Module I64 := Wasm_int.Int64.

(* Bit i is the coefficient of X^i. Adding coefficients modulo two
   never increases the degree, so no polynomial reduction is needed. *)
Definition sum (x y : I64.int) :=
  I64.repr (Z.lxor (I64.unsigned x) (I64.unsigned y)).
(* Multiply in the polynomial basis. Shifting past bit 63 contributes
   X^4 + X^3 + X + 1, the low mask 27. *)
Definition times_x (x : Z) :=
  Z.lxor (Z.land (Z.shiftl x 1) (2^64 - 1))
         (if Z.testbit x 63 then 27 else 0).
Fixpoint accumulate (bits : nat) (x y : Z) : Z :=
  match bits with
  | O => 0%Z
  | S n => Z.lxor (if Z.odd y then x else 0%Z)
                  (accumulate n (times_x x) (Z.shiftr y 1))
  end.
Definition product (x y : I64.int) :=
  I64.repr (accumulate 64 (I64.unsigned x) (I64.unsigned y)).

Example top_bit_reduces : times_x (2^63) = 27%Z.
Proof. reflexivity. Qed.

Definition word (x : I64.int) := VAL_num (VAL_int64 x).
Definition signature := Tf [T_num T_i64; T_num T_i64] [T_num T_i64].
Definition unary_signature := Tf [T_num T_i64] [T_num T_i64].
Definition square_signature := unary_signature.

(* Zero maps to zero. A nonzero word must multiply by its result to one. *)
Definition inverse_result (x y : I64.int) : Prop :=
  if Z.eqb (I64.unsigned x) 0 then y = I64.zero
  else product x y = I64.one.

Example inverse_zero : inverse_result I64.zero I64.zero.
Proof. reflexivity. Qed.
Example inverse_x : inverse_result (I64.repr 2) (I64.repr 0x800000000000000d).
Proof. vm_compute. reflexivity. Qed.

Definition exported_as (label : string) (m : module) i :=
  In (Build_module_export (list_byte_of_string label) (MED_func i)) (mod_exports m).

Definition interface_for ty (label : string) (m : module) : Prop :=
  mod_imports m = [] /\ mod_start m = None /\
  mod_mems m = [] /\ mod_globals m = [] /\ mod_tables m = [] /\
  mod_datas m = [] /\ mod_elems m = [] /\
  exists index fn,
    exported_as label m index /\
    lookup_N (mod_funcs m) index = Some fn /\
    lookup_N (mod_types m) (modfunc_type fn) = Some ty.

Definition interface := interface_for signature.

Section Calls.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition linked (label : string) (m : module) (s : store_record) (inst : moduleinst) (a : funcaddr) :=
  inst_types inst = mod_types m /\
  Forall2 (fun fn addr => exists ty,
    lookup_N (mod_types m) (modfunc_type fn) = Some ty /\
    lookup_N (s_funcs s) addr = Some (FC_func_native ty inst fn))
    (mod_funcs m) (inst_funcs inst) /\
  exists i, exported_as label m i /\ lookup_N (inst_funcs inst) i = Some a.

Definition state := (host_state * store_record * frame * list administrative_instruction)%type.

(* A finite derivation must cover every successor. A stuck state other
   than the required terminal result cannot close a branch. *)
Inductive finishes (goal : state) : state -> Prop :=
| done : (forall t, ~ reduce_tuple goal t) -> finishes goal goal
| step : forall s, (exists t, reduce_tuple s t) ->
    (forall t, reduce_tuple s t -> finishes goal t) -> finishes goal s.

Definition correct (label : string) (op : I64.int -> I64.int -> I64.int) (m : module) : Prop :=
  (exists s inst a, linked label m s inst a) /\
  forall s inst a, linked label m s inst a ->
  forall hs caller x y,
    finishes (hs, s, caller, v_to_e_list [word (op x y)])
             (hs, s, caller, v_to_e_list [word x; word y] ++ [AI_invoke a]).

(* A unary invocation must compute the same reduced product as x times x. *)
Definition square_correct (m : module) : Prop :=
  (exists s inst a, linked "k_square" m s inst a) /\
  forall s inst a, linked "k_square" m s inst a ->
  forall hs caller x,
    finishes (hs, s, caller, v_to_e_list [word (product x x)])
             (hs, s, caller, v_to_e_list [word x] ++ [AI_invoke a]).

(* Choose one result for the input before quantifying over executions. *)
Definition inv_correct (m : module) : Prop :=
  (exists s inst a, linked "k_inv" m s inst a) /\
  forall x, exists y, inverse_result x y /\
    forall s inst a, linked "k_inv" m s inst a ->
    forall hs caller,
      finishes (hs, s, caller, v_to_e_list [word y])
               (hs, s, caller, v_to_e_list [word x] ++ [AI_invoke a]).
End Calls.

Definition implements (label : string) (op : I64.int -> I64.int -> I64.int) (bytes : list Byte.byte) : Prop :=
  exists m, run_parse_module bytes = Some m /\ interface label m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @correct hfc memory runtime label op m.

Definition add := implements "k_add" sum.
Definition mul := implements "k_mul" product.
Definition square (bytes : list Byte.byte) : Prop :=
  exists m, run_parse_module bytes = Some m /\ interface_for square_signature "k_square" m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @square_correct hfc memory runtime m.

Definition inv (bytes : list Byte.byte) : Prop :=
  exists m, run_parse_module bytes = Some m /\ interface_for unary_signature "k_inv" m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @inv_correct hfc memory runtime m.

Definition accepted (bytes : list Byte.byte) :=
  add bytes /\ mul bytes /\ square bytes /\ inv bytes.
