From Stdlib Require Import List ZArith Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From Specs Require FieldEContract KeccakContract HashContract.
Import ListNotations.
Local Open Scope list_scope.
Module F := FieldEContract.
Module H := HashContract.

(* The answer of the export: Keccak-256 of two parts, read as one string. *)
Definition hash_parts (left right : list F.B8.int) : list F.B8.int :=
  H.keccak_hash (left ++ right).

(* The two functions of the pinned merkle.rs. hash_pair copies two digests
   into 64 bytes and panics on any other length. hash_leaf writes the words of
   a leaf image little-endian, which KeccakContract.encode does as well. *)
Definition hash_pair (left right : list F.B8.int) : option (list F.B8.int) :=
  if (Nat.eqb (List.length left) 32 && Nat.eqb (List.length right) 32)%bool
  then Some (H.keccak_hash (left ++ right)) else None.
Definition hash_leaf (image : list F.I64.int) : list F.B8.int :=
  H.keccak_hash (KeccakContract.encode image).

(* One export serves both. Two digests give the node above them. A prefix of
   zero bytes and the bytes of a row give the hash of the whole leaf image. *)
Lemma node left right :
  List.length left = 32 -> List.length right = 32 ->
  hash_pair left right = Some (hash_parts left right).
Proof. intros L R. unfold hash_pair. rewrite L, R. reflexivity. Qed.
Lemma zero_words n :
  KeccakContract.encode (repeat F.I64.zero n) = repeat F.B8.zero (8 * n).
Proof.
  induction n as [|n IH]; [reflexivity|]. rewrite Nat.mul_succ_r, Nat.add_comm, repeat_app, <- IH.
  reflexivity.
Qed.
Lemma leaf zeros row :
  hash_parts (repeat F.B8.zero (8 * zeros)) (KeccakContract.encode row) =
  hash_leaf (repeat F.I64.zero zeros ++ row).
Proof.
  unfold hash_parts, hash_leaf. rewrite <- zero_words. unfold KeccakContract.encode.
  rewrite flat_map_app. reflexivity.
Qed.

(* The digest was obtained from the pinned hash_pair. The order of the children
   and the zero words of a leaf are part of the answer. *)
Definition ascending (from : nat) :=
  List.map (fun i => F.B8.repr (Z.of_nat i)) (seq from 32).
Definition digest_of (left right : list F.B8.int) :=
  List.map F.B8.unsigned (hash_parts left right).
Example known_node :
  digest_of (ascending 0) (ascending 32) =
  [0x00; 0x20; 0x30; 0xbd; 0xe3; 0xd4; 0xcf; 0x89;
   0x91; 0x96; 0x49; 0x77; 0x5c; 0xd7; 0x18; 0x75;
   0xc4; 0xd0; 0xab; 0x17; 0x08; 0xa3; 0x80; 0xe0;
   0x3f; 0xef; 0xc3; 0xa2; 0x8a; 0xa2; 0x48; 0x31]%Z.
Proof. vm_compute. reflexivity. Qed.
Example children_are_ordered :
  digest_of (ascending 32) (ascending 0) <> digest_of (ascending 0) (ascending 32).
Proof. vm_compute. discriminate. Qed.
Example zero_prefix_counts :
  digest_of (repeat F.B8.zero 8) (ascending 0) <> digest_of [] (ascending 0).
Proof. vm_compute. discriminate. Qed.

Definition regions
    (left left_len right right_len out out_len scratch scratch_len : F.I32.int) : Prop :=
  (F.I32.unsigned left_len mod 8 = 0 /\ F.I32.unsigned right_len mod 8 = 0)%Z /\
  F.in_bounds left left_len /\ F.in_bounds right right_len /\
  F.in_bounds out out_len /\ F.in_bounds scratch scratch_len /\
  F.disjoint left left_len right right_len /\ F.disjoint left left_len out out_len /\
  F.disjoint left left_len scratch scratch_len /\ F.disjoint right right_len out out_len /\
  F.disjoint right right_len scratch scratch_len /\ F.disjoint out out_len scratch scratch_len.

(* hash.digest reads one contiguous input. Scratch has room for both parts and
   for the scratch of hash.digest. The sum is taken in Z and may pass 2^32.
   Then no scratch is large enough. *)
Definition enough (left_len right_len out_len scratch_len : F.I32.int) : Prop :=
  (Z.of_nat H.digest_bytes <= F.I32.unsigned out_len /\
   H.min_scratch + F.I32.unsigned left_len + F.I32.unsigned right_len <=
     F.I32.unsigned scratch_len)%Z.

Definition signature := Tf (repeat F.i32 8) [F.i32].
Definition digest_import ty := Build_module_import
  (list_byte_of_string "hash") (list_byte_of_string "hash_digest") (MID_func ty).

(* merkle.open will import functions from transcript. They have arbitrary
   typed behavior for this obligation. *)
Definition allowed (m : module) (i : module_import) :=
  i = F.memory_import \/
  exists ty, imp_desc i = MID_func ty /\
    ((i = digest_import ty /\ lookup_N (mod_types m) ty = Some F.signature) \/
     imp_module i = list_byte_of_string "transcript").

Definition interface (m : module) :=
  Forall (allowed m) (mod_imports m) /\
  List.length (List.filter F.is_memory (mod_imports m)) = 1 /\
  (exists ty, In (digest_import ty) (mod_imports m)) /\
  mod_start m = None /\ mod_mems m = [] /\ mod_globals m = [] /\
  mod_tables m = [] /\ mod_datas m = [] /\ mod_elems m = [] /\
  exists own fn,
    F.exported_as "merkle_hash" m (N.of_nat (List.length (F.function_imports m)) + own)%N /\
    lookup_N (mod_funcs m) own = Some fn /\
    lookup_N (mod_types m) (modfunc_type fn) = Some signature.

Section Calls.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* F.linked checks function types, native bodies, exports and the shared
   memory. H.digest_linked does the same for the hash module and resolves its
   own imports from keccak. Every import from hash resolves to its export ha
   in the same store and memory, in function-index order. *)
Definition linked m hm km s inst a ma :=
  F.linked "merkle_hash" m s inst a ma /\
  exists hi ha, H.digest_linked hm km s hi ha ma /\
    Forall2 (fun imp addr => imp_module imp = list_byte_of_string "hash" -> addr = ha)
      (List.filter (fun imp => negb (F.is_memory imp)) (mod_imports m))
      (firstn (List.length (F.function_imports m)) (inst_funcs inst)).

(* Only [out, out + 32) and [scratch, scratch + scratch_len) may differ between
   s and t. Both parts are read from the initial memory. *)
Definition written (ma : memaddr)
    (left left_len right right_len out scratch scratch_len : F.I32.int)
    (s t : store_record) : Prop :=
  s_funcs t = s_funcs s /\ s_tables t = s_tables s /\ s_globals t = s_globals s /\
  s_elems t = s_elems s /\ s_datas t = s_datas s /\
  List.length (s_mems t) = List.length (s_mems s) /\
  (forall other, other <> ma -> lookup_N (s_mems t) other = lookup_N (s_mems s) other) /\
  exists before after xs ys,
    lookup_N (s_mems s) ma = Some before /\ lookup_N (s_mems t) ma = Some after /\
    meminst_type after = meminst_type before /\ mem_length after = mem_length before /\
    read_bytes before (Z.to_N (F.I32.unsigned left)) (Z.to_nat (F.I32.unsigned left_len)) = Some xs /\
    List.length xs = Z.to_nat (F.I32.unsigned left_len) /\
    read_bytes before (Z.to_N (F.I32.unsigned right)) (Z.to_nat (F.I32.unsigned right_len)) = Some ys /\
    List.length ys = Z.to_nat (F.I32.unsigned right_len) /\
    read_bytes after (Z.to_N (F.I32.unsigned out)) H.digest_bytes = Some (hash_parts xs ys) /\
    forall x : N,
      ~ (F.I32.unsigned out <= Z.of_N x < F.I32.unsigned out + Z.of_nat H.digest_bytes)%Z ->
      ~ H.in_region x scratch scratch_len ->
      mem_lookup x (meminst_data after) = mem_lookup x (meminst_data before).

(* Invalid regions take precedence over short output or short scratch. Both
   errors leave the whole store unchanged. *)
Definition outcome (ma : memaddr)
    (left left_len right right_len out out_len scratch scratch_len : F.I32.int)
    (s t : store_record) (result : F.I32.int) : Prop :=
  let valid := regions left left_len right right_len out out_len scratch scratch_len in
  let room := enough left_len right_len out_len scratch_len in
  (~ valid /\ result = F.I32.repr (-2) /\ t = s) \/
  (valid /\ ~ room /\ result = F.I32.repr (-1) /\ t = s) \/
  (valid /\ room /\ result = F.I32.repr (Z.of_nat H.digest_bytes) /\
   written ma left left_len right right_len out scratch scratch_len s t).

Definition correct m hm km :=
  (exists s inst a ma, linked m hm km s inst a ma) /\
  forall s inst a ma, linked m hm km s inst a ma ->
  forall hs caller left left_len right right_len out out_len scratch scratch_len,
    KeccakContract.finishes
      (fun final => exists t result,
        final = (hs, t, caller, v_to_e_list [KeccakContract.word result]) /\
        outcome ma left left_len right right_len out out_len scratch scratch_len s t result)
      (hs, s, caller,
       v_to_e_list (List.map KeccakContract.word
         [left; left_len; right; right_len; out; out_len; scratch; scratch_len]) ++
       [AI_invoke a]).
End Calls.

Definition hash (merkle_bytes hash_bytes keccak_bytes : list Byte.byte) : Prop :=
  H.digest hash_bytes keccak_bytes /\
  exists m hm km, run_parse_module merkle_bytes = Some m /\
    run_parse_module hash_bytes = Some hm /\ run_parse_module keccak_bytes = Some km /\
    interface m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @correct hfc memory runtime m hm km.

(* This milestone uses neither e_bytes nor k_bytes. The replay compiles the
   proofs of the providers, which name them, so this target has to bind them. *)
Definition accepted (merkle_bytes hash_bytes e_bytes keccak_bytes k_bytes : list Byte.byte) :=
  hash merkle_bytes hash_bytes keccak_bytes.
