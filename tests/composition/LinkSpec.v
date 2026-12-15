From Stdlib Require Import List Strings.Byte Strings.String NArith ZArith.
From Wasm Require Import datatypes operations opsem binary_format_parser.
Import ListNotations.
Local Open Scope N_scope.

Definition sig7 := Tf [] [T_num T_i32].
Definition seven := VAL_int32 (Wasm_int.Int32.repr 7%Z).
Definition constant := Build_module_func 0 [] [BI_const_num seven].
Definition forward := Build_module_func 0 [] [BI_call 0].
Definition shared := Build_module_import (list_byte_of_string "env") (list_byte_of_string "memory")
    (MID_mem (Build_limits 65536 (Some 65536))).
Definition imported := Build_module_import (list_byte_of_string "provider")
    (list_byte_of_string "value") (MID_func 0).
Definition expose label i := Build_module_export (list_byte_of_string label) (MED_func i).
Definition single label := Build_module [sig7] [constant] [] [] [] [] [] None
    [shared] [expose label 0].
Definition pair := Build_module [sig7] [constant; forward] [] [] [] [] [] None
    [shared; imported] [expose "own" 1; expose "forward" 2].

(* The synthetic linker assigns store address 0 to the provider. Both
   instances refer to memory 0. The parameter is an arbitrary memory. *)
Definition instance7 addresses := Build_moduleinst [sig7] addresses [] [0] [] [] [] [].
Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.
Definition returns7 s addr :=
  forall (hs : host_state) caller,
    reduce_trans (hs, s, caller, [AI_invoke addr])
                 (hs, s, caller, v_to_e_list [VAL_num seven]).
Definition constant_calls := forall s addr inst,
  lookup_N (s_funcs s) addr = Some (FC_func_native sig7 inst constant) ->
  returns7 s addr.
Definition linked_store (mem : meminst) : store_record :=
  Build_store_record [FC_func_native sig7 (instance7 [0]) constant;
                      FC_func_native sig7 (instance7 [0;1;2]) constant;
                      FC_func_native sig7 (instance7 [0;1;2]) forward] [] [mem] [] [] [].
End Execution.

Definition calls := forall (h : host_function_class) (m : BlockUpdateMemory)
  (r : @host h m), @constant_calls h m r.
Definition provide bytes := run_parse_module bytes = Some (single "value") /\ calls.
Definition own bytes :=
  (run_parse_module bytes = Some (single "own") \/ run_parse_module bytes = Some pair) /\ calls.
Definition compose consumer provider :=
  run_parse_module consumer = Some pair /\ provide provider /\
  forall (h : host_function_class) (m : BlockUpdateMemory) (r : @host h m) mem,
    @returns7 h m r (linked_store mem) 2.
Definition accepted consumer provider := own consumer /\ compose consumer provider.
