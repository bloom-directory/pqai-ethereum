From Stdlib Require Import List ZArith Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From Specs Require FieldEContract.
Import ListNotations.
Local Open Scope list_scope.
Module F := FieldEContract.

(* The digest has four little-endian words. Each consecutive pair occupies
   the two low coefficients of one E element, in transcript order. *)
Definition half (bs : list F.B8.int) (i : nat) : F.E :=
  {| F.c0 := F.limb bs i; F.c1 := F.limb bs (S i); F.c2 := F.I64.zero |}.
Definition result_bytes bs := F.encode (half bs 0) ++ F.encode (half bs 2).

Definition ascending := List.map (fun i => F.B8.repr (Z.of_nat i)) (seq 0 32).
Example ordered_words :
  List.map F.I64.unsigned
    [F.c0 (half ascending 0); F.c1 (half ascending 0);
     F.c0 (half ascending 2); F.c1 (half ascending 2)] =
  [0x0706050403020100; 0x0f0e0d0c0b0a0908; 0x1716151413121110; 0x1f1e1d1c1b1a1918]%Z.
Proof. vm_compute. reflexivity. Qed.
Example ordered_bytes :
  List.map F.B8.unsigned (result_bytes ascending) =
    List.map F.B8.unsigned (firstn 16 ascending) ++ repeat 0%Z 8 ++
    List.map F.B8.unsigned (skipn 16 ascending) ++ repeat 0%Z 8.
Proof. vm_compute. reflexivity. Qed.

Definition regions (p l q n r k : F.I32.int) :=
  F.I32.unsigned l = 32%Z /\
  F.in_bounds p l /\ F.in_bounds q n /\ F.in_bounds r k /\
  F.disjoint p l q n /\ F.disjoint p l r k /\ F.disjoint q n r k.

Definition codec_import ty := Build_module_import
  (list_byte_of_string "field-e") (list_byte_of_string "e_codec") (MID_func ty).

(* Leave room for hash.digest. The halves proof must work for any typed
   implementation of a future permutation import. *)
Definition allowed (m : module) (i : module_import) :=
  i = F.memory_import \/
  exists ty, lookup_N (mod_types m) ty = Some F.signature /\
    (i = codec_import ty \/ i = Build_module_import
      (list_byte_of_string "keccak") (list_byte_of_string "keccak_permute") (MID_func ty)).

Definition interface (m : module) :=
  Forall (allowed m) (mod_imports m) /\
  List.length (List.filter F.is_memory (mod_imports m)) = 1 /\
  (exists ty, In (codec_import ty) (mod_imports m)) /\
  mod_start m = None /\ mod_mems m = [] /\ mod_globals m = [] /\
  mod_tables m = [] /\ mod_datas m = [] /\ mod_elems m = [] /\
  exists own fn,
    F.exported_as "hash_halves" m (N.of_nat (List.length (F.function_imports m)) + own)%N /\
    lookup_N (mod_funcs m) own = Some fn /\
    lookup_N (mod_types m) (modfunc_type fn) = Some F.signature.

Section Calls.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* F.linked checks function types, native bodies, exports and the shared
   memory. Match import names to addresses in function-index order. *)
Definition linked m em s inst a ma :=
  F.linked "hash_halves" m s inst a ma /\
  exists ei ea, F.linked "e_codec" em s ei ea ma /\
    Forall2 (fun imp addr => imp_module imp = list_byte_of_string "field-e" -> addr = ea)
      (List.filter (fun imp => negb (F.is_memory imp)) (mod_imports m))
      (firstn (List.length (F.function_imports m)) (inst_funcs inst)).

Definition written (ma : memaddr) (p q : F.I32.int) (s t : store_record) :=
  s_funcs t = s_funcs s /\ s_tables t = s_tables s /\ s_globals t = s_globals s /\
  s_elems t = s_elems s /\ s_datas t = s_datas s /\
  List.length (s_mems t) = List.length (s_mems s) /\
  (forall other, other <> ma -> lookup_N (s_mems t) other = lookup_N (s_mems s) other) /\
  exists before after bs,
    lookup_N (s_mems s) ma = Some before /\ lookup_N (s_mems t) ma = Some after /\
    meminst_type after = meminst_type before /\ mem_length after = mem_length before /\
    read_bytes before (Z.to_N (F.I32.unsigned p)) 32 = Some bs /\ List.length bs = 32 /\
    read_bytes after (Z.to_N (F.I32.unsigned q)) 48 = Some (result_bytes bs) /\
    forall x : N,
      (Z.of_N x < F.I32.unsigned q \/ F.I32.unsigned q + 48 <= Z.of_N x)%Z ->
      mem_lookup x (meminst_data after) = mem_lookup x (meminst_data before).

Definition outcome ma p l q n r k s t result :=
  let valid := regions p l q n r k in
  (~ valid /\ result = F.I32.repr (-2) /\ t = s) \/
  (valid /\ (F.I32.unsigned n < 48)%Z /\ result = F.I32.repr (-1) /\ t = s) \/
  (valid /\ (48 <= F.I32.unsigned n)%Z /\ result = F.I32.repr 48 /\ written ma p q s t).

Definition correct m em :=
  (exists s inst a ma, linked m em s inst a ma) /\
  forall s inst a ma, linked m em s inst a ma ->
  forall hs caller p l q n r k,
    F.finishes
      (fun final => exists t result,
        final = (hs, t, caller, v_to_e_list [F.word result]) /\
        outcome ma p l q n r k s t result)
      (hs, s, caller, v_to_e_list (List.map F.word [p; l; q; n; r; k]) ++ [AI_invoke a]).
End Calls.

Definition halves (hash_bytes e_bytes : list Byte.byte) : Prop :=
  F.codec e_bytes /\
  exists m em, run_parse_module hash_bytes = Some m /\ run_parse_module e_bytes = Some em /\
    interface m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @correct hfc memory runtime m em.
Definition accepted := halves.
