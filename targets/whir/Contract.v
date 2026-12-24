From Stdlib Require Import List NArith ZArith Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From Specs Require ProtocolContract.
Import ListNotations.
Local Open Scope list_scope.
Module P := ProtocolContract.

(* Constants of the pinned whir.rs and layout.rs. Sizes and rates are base-two
   logarithms, for a stack of 2^log_n words at code rate 2^-log_inv_rate. *)
Definition min_stacked_log := 16%Z.
Definition min_log_inv_rate := 1%Z.
Definition initial_fold := 6%Z.
Definition later_fold := 4%Z.
Definition initial_reduction := 3%Z.
Definition later_reduction := 1%Z.
Definition residual_max := 5%Z.

(* WHIR_QUERIES, one count per level. The four rows are the inverse rate
   logs 1 to 4 and the fifteen entries of a row the stack logs 16 to 30.
   Each line holds the sizes with three, four, five or six levels. *)
Definition query_table : list (list (list Z)) := [
  [[223;56;30]; [223;56;31]; [223;56;32]; [223;56;32];
   [223;56;32;22]; [223;56;32;22]; [224;56;32;23]; [224;56;32;23];
   [224;56;32;23;17]; [224;56;32;23;17]; [224;56;32;23;18]; [225;56;32;23;18];
   [225;56;32;23;18;14]; [225;56;32;23;18;14]; [226;56;32;23;18;14]];
  [[112;45;27]; [112;45;28]; [112;45;28]; [112;45;28];
   [112;45;28;20]; [112;45;28;20]; [112;45;28;21]; [112;45;28;21];
   [112;45;28;21;16]; [112;45;28;21;16]; [112;45;28;21;16]; [112;45;28;21;16];
   [112;45;28;21;16;13]; [113;45;28;21;16;14]; [113;45;28;21;17;14]];
  [[75;37;24]; [75;37;25]; [75;38;25]; [75;38;25];
   [75;38;25;18]; [75;38;25;19]; [75;38;25;19]; [75;38;25;19];
   [75;38;25;19;15]; [75;38;25;19;15]; [75;38;25;19;15]; [75;38;25;19;15];
   [75;38;25;19;15;13]; [75;38;25;19;15;13]; [75;38;25;19;16;13]];
  [[56;32;22]; [56;32;22]; [56;32;23]; [56;32;23];
   [56;32;23;17]; [56;32;23;17]; [56;32;23;18]; [56;32;23;18];
   [56;32;23;18;14]; [56;32;23;18;14]; [56;32;23;18;14]; [56;32;23;18;15];
   [56;32;23;18;15;12]; [57;32;23;18;15;12]; [57;33;23;18;15;12]]]%Z.

(* The checked lookups of whir_queries. The entire word is compared before it
   becomes an index, so 2^32 + 16 has no entry. *)
Definition entry {A} (low x : Z) (row : list A) : option A :=
  if (Z.leb low x && Z.ltb (x - low) (Z.of_nat (List.length row)))%bool
  then nth_error row (Z.to_nat (x - low)) else None.
Definition whir_queries (log_n log_inv_rate : Z) : option (list Z) :=
  match entry min_log_inv_rate log_inv_rate query_table with
  | Some row => entry min_stacked_log log_n row
  | None => None
  end.

(* The levels after the first, as pairs of fold count and inverse rate log.
   While more than residual_max variables remain, a level raises the rate by
   the previous fold minus the pending domain reduction. It then folds
   later_fold variables, or all that remain. Each level folds at least one
   variable, so log_n rounds are enough. *)
Fixpoint later_levels (rounds : nat) (remaining fold rate reduction : Z) : list (Z * Z) :=
  match rounds with
  | O => []
  | S rounds =>
      if Z.leb remaining residual_max then []
      else
        let rate := (rate + fold - reduction)%Z in
        let fold := Z.min later_fold remaining in
        (fold, rate) :: later_levels rounds (remaining - fold) fold rate later_reduction
  end.
Definition ladder (log_n log_inv_rate : Z) : list (Z * Z) :=
  (initial_fold, log_inv_rate) ::
  later_levels (Z.to_nat log_n) (log_n - initial_fold)
    initial_fold log_inv_rate initial_reduction.

(* A level is its fold count, inverse rate log and query count. The errors
   are the two that derive_config names, in the order it checks them. *)
Inductive derived := Config (levels : list (Z * Z * Z)) | WhirShape | QueryCountLadder.
Definition derive_config (log_n log_inv_rate : Z) : derived :=
  match whir_queries log_n log_inv_rate with
  | None => WhirShape
  | Some queries =>
      let shape := ladder log_n log_inv_rate in
      if Nat.eqb (List.length queries) (List.length shape)
      then Config (combine shape queries) else QueryCountLadder
  end.

(* One byte per value. A ladder starts with its number of levels, which is at
   least three, and ends with its last level. An error is a single byte below
   three. *)
Definition report (d : derived) : list Z :=
  match d with
  | Config levels =>
      Z.of_nat (List.length levels) ::
      flat_map (fun '(fold, rate, queries) => [fold; rate; queries]) levels
  | WhirShape => [1]
  | QueryCountLadder => [2]
  end%Z.
Definition response (bs : list P.B8.int) : list P.B8.int :=
  List.map P.B8.repr (report (derive_config (P.field bs 0) (P.field bs 1))).

(* The longest response has 19 bytes. Every pair needs this capacity, so the
   capacity rule does not depend on the input. *)
Definition capacity := 19%Z.

Definition stack_logs := List.map Z.of_nat (seq 16 15).
Definition rate_logs := [1;2;3;4]%Z.
Definition fold_sum (levels : list (Z * Z)) := fold_right Z.add 0%Z (List.map fst levels).

Example table_dimensions : List.map (@List.length (list Z)) query_table = [15;15;15;15].
Proof. reflexivity. Qed.
Example level_counts :
  List.map (fun n => List.length (ladder n 1)) stack_logs =
  [3;3;3;3; 4;4;4;4; 5;5;5;5; 6;6;6].
Proof. reflexivity. Qed.
Example fold_sums :
  List.map (fun n => fold_sum (ladder n 1)) stack_logs =
  [14;14;14;14; 18;18;18;18; 22;22;22;22; 26;26;26]%Z.
Proof. reflexivity. Qed.
Example smallest_stack :
  derive_config 16 1 = Config [(6,1,223); (4,4,56); (4,7,30)]%Z.
Proof. reflexivity. Qed.
Example residual_of_five :
  derive_config 27 2 = Config [(6,2,112); (4,5,45); (4,8,28); (4,11,21); (4,14,16)]%Z.
Proof. reflexivity. Qed.
Example largest_stack :
  derive_config 30 4 =
  Config [(6,4,57); (4,7,33); (4,10,23); (4,13,18); (4,16,15); (4,19,12)]%Z.
Proof. reflexivity. Qed.

(* All 60 admitted pairs have one count per level, and any other pair has no
   table entry. No input reaches QueryCountLadder. At most five variables
   remain. The first byte is no error code, no value is zero or needs a second
   byte, and every response fits in the capacity. *)
Example every_admitted_pair :
  forallb (fun log_n => forallb (fun log_inv_rate =>
    match derive_config log_n log_inv_rate with
    | Config levels =>
        let left := (log_n - fold_sum (List.map fst levels))%Z in
        let values := report (Config levels) in
        (Z.leb 0 left && Z.leb left residual_max && Nat.leb 3 (List.length levels) &&
         forallb (fun x => Z.leb 1 x && Z.leb x 255) values &&
         Z.leb (Z.of_nat (List.length values)) capacity)%bool
    | _ => false
    end) rate_logs) stack_logs = true.
Proof. vm_compute. reflexivity. Qed.
Example invalid_neighbors :
  List.map (fun '(log_n, log_inv_rate) => derive_config log_n log_inv_rate)
    [(15,1); (31,4); (16,0); (30,5); (2^32+16,1); (16,2^32+1); (2^64-1,2^64-1)]%Z =
  repeat WhirShape 7.
Proof. vm_compute. reflexivity. Qed.

(* protocol.parameters reports the same window in its bytes 12 and 13. *)
Definition in_window (log_n log_inv_rate : Z) : bool :=
  let flags := P.report (fun i => nth i [0; log_n; log_inv_rate]%Z 0%Z) in
  (Z.eqb (nth 12 flags 0%Z) 1 && Z.eqb (nth 13 flags 0%Z) 1)%bool.
Example same_window :
  forallb (fun log_n => forallb (fun log_inv_rate =>
    Bool.eqb (in_window log_n log_inv_rate)
      (match derive_config log_n log_inv_rate with WhirShape => false | _ => true end))
    (List.map Z.of_nat (seq 0 8))) (List.map Z.of_nat (seq 0 40)) = true.
Proof. vm_compute. reflexivity. Qed.

(* The first input word is the stack log. Both words are little-endian. *)
Example response_bytes :
  List.map P.B8.unsigned
    (response (List.map P.B8.repr ([16;0;0;0;0;0;0;0] ++ [1;0;0;0;0;0;0;0])%Z)) =
  [3; 6;1;223; 4;4;56; 4;7;30]%Z.
Proof. vm_compute. reflexivity. Qed.
Example rejected_bytes :
  List.map P.B8.unsigned
    (response (List.map P.B8.repr ([16;0;0;0;1;0;0;0] ++ [1;0;0;0;0;0;0;0])%Z)) = [1]%Z.
Proof. vm_compute. reflexivity. Qed.

Definition regions (input input_len out out_len scratch scratch_len : P.I32.int) : Prop :=
  P.I32.unsigned input_len = 16%Z /\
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

(* The later whir milestones import functions from these targets. They have
   arbitrary typed behavior for the config obligation. *)
Definition later_providers :=
  ["field-k"; "field-e"; "multilinear"; "transcript"; "merkle"; "sumcheck"]%string.
Definition allowed (m : module) (i : module_import) :=
  i = P.memory_import \/
  exists ty, imp_desc i = MID_func ty /\
    ((i = parameters_import ty /\ lookup_N (mod_types m) ty = Some P.signature) \/
     In (imp_module i) (List.map list_byte_of_string later_providers)).

Definition interface (m : module) :=
  Forall (allowed m) (mod_imports m) /\
  List.length (List.filter is_memory (mod_imports m)) = 1 /\
  (exists ty, In (parameters_import ty) (mod_imports m)) /\
  mod_start m = None /\ mod_mems m = [] /\ mod_globals m = [] /\
  mod_tables m = [] /\ mod_datas m = [] /\ mod_elems m = [] /\
  exists own fn,
    P.exported_as "whir_config" m (N.of_nat (List.length (function_imports m)) + own)%N /\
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
  exists i, P.exported_as "whir_config" m i /\ lookup_N (inst_funcs inst) i = Some a.

(* Only the bytes of the answer at out may differ between s and t. *)
Definition written (ma : memaddr) (out : P.I32.int) (answer : list P.B8.int)
    (s t : store_record) : Prop :=
  s_funcs t = s_funcs s /\ s_tables t = s_tables s /\ s_globals t = s_globals s /\
  s_elems t = s_elems s /\ s_datas t = s_datas s /\
  List.length (s_mems t) = List.length (s_mems s) /\
  (forall other, other <> ma -> lookup_N (s_mems t) other = lookup_N (s_mems s) other) /\
  exists before after,
    lookup_N (s_mems s) ma = Some before /\ lookup_N (s_mems t) ma = Some after /\
    meminst_type after = meminst_type before /\
    mem_length after = mem_length before /\
    read_bytes after (Z.to_N (P.I32.unsigned out)) (List.length answer) = Some answer /\
    forall x : N,
      (Z.of_N x < P.I32.unsigned out \/
       P.I32.unsigned out + Z.of_nat (List.length answer) <= Z.of_N x)%Z ->
      mem_lookup x (meminst_data after) = mem_lookup x (meminst_data before).

(* Invalid regions take precedence over a short output. Both leave the whole
   store unchanged. Otherwise the input is read from the initial memory. A
   rejected pair is an ordinary response. *)
Definition outcome (ma : memaddr) (input input_len out out_len scratch scratch_len : P.I32.int)
    (s t : store_record) (result : P.I32.int) : Prop :=
  let valid := regions input input_len out out_len scratch scratch_len in
  (~ valid /\ result = P.I32.repr (-2) /\ t = s) \/
  (valid /\ (P.I32.unsigned out_len < capacity)%Z /\ result = P.I32.repr (-1) /\ t = s) \/
  (valid /\ (capacity <= P.I32.unsigned out_len)%Z /\
   exists before bs,
     lookup_N (s_mems s) ma = Some before /\
     read_bytes before (Z.to_N (P.I32.unsigned input)) 16 = Some bs /\ List.length bs = 16 /\
     result = P.I32.repr (Z.of_nat (List.length (response bs))) /\
     written ma out (response bs) s t).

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

Definition config (whir_bytes protocol_bytes : list Byte.byte) : Prop :=
  P.parameters protocol_bytes /\
  exists m pm, run_parse_module whir_bytes = Some m /\
    run_parse_module protocol_bytes = Some pm /\
    interface m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @correct hfc memory runtime m pm.
Definition accepted := config.
