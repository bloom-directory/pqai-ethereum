From Stdlib Require Import List ZArith Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From Specs Require FieldEContract KeccakContract.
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

(* Both milestones allow these imports. Each proof must work for any typed
   implementation of the import its milestone doesn't use. *)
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

(* hash.digest: Keccak-256 with rate 136, 0x01 ... 0x80 padding and the first
   32 bytes of the state as the digest, as in the pinned verifier. *)
Definition rate : nat := 136.
Definition state_bytes : nat := 200.
Definition digest_bytes : nat := 32.
Definition min_scratch : Z := 400%Z.

(* Byte-wise XOR of a 136-byte block into the rate portion of a 200-byte state. *)
Fixpoint xor_prefix (block state : list F.B8.int) : list F.B8.int :=
  match block, state with
  | [], rest => rest
  | b :: bs, s :: ss => F.B8.xor b s :: xor_prefix bs ss
  | _ :: _, [] => []
  end.

Definition pad_block (tail : list F.B8.int) : list F.B8.int :=
  let n := List.length tail in
  if Nat.eqb n (rate - 1) then
    tail ++ [F.B8.repr 0x81]
  else
    tail ++ [F.B8.repr 0x01] ++ repeat F.B8.zero (rate - 2 - n) ++ [F.B8.repr 0x80].

(* Split an arbitrary message into 136-byte padded blocks, guarded by fuel. *)
Fixpoint blocks_aux (fuel : nat) (bs : list F.B8.int) : list (list F.B8.int) :=
  match fuel with
  | O => [pad_block bs]
  | S fuel' =>
      if Nat.ltb (List.length bs) rate then
        [pad_block bs]
      else
        firstn rate bs :: blocks_aux fuel' (skipn rate bs)
  end.

Definition absorb_blocks (bs : list F.B8.int) : list (list F.B8.int) :=
  blocks_aux (List.length bs) bs.

Definition absorb_step (state block : list F.B8.int) : list F.B8.int :=
  KeccakContract.permutation (xor_prefix block state).

Definition keccak_hash (bs : list F.B8.int) : list F.B8.int :=
  firstn digest_bytes (fold_left absorb_step (absorb_blocks bs) (repeat F.B8.zero state_bytes)).

(* Known Keccak-256 vectors from pinned leanVM crates/verifier/src/hash.rs
   across the 136-byte block boundary (lengths 0, 135, 136, 137). *)
Definition ascending_bytes (n : nat) : list F.B8.int :=
  List.map (fun i => F.B8.repr (Z.of_nat i)) (seq 0 n).

Example digest_empty :
  List.map F.B8.unsigned (keccak_hash []) =
  [0xc5; 0xd2; 0x46; 0x01; 0x86; 0xf7; 0x23; 0x3c;
   0x92; 0x7e; 0x7d; 0xb2; 0xdc; 0xc7; 0x03; 0xc0;
   0xe5; 0x00; 0xb6; 0x53; 0xca; 0x82; 0x27; 0x3b;
   0x7b; 0xfa; 0xd8; 0x04; 0x5d; 0x85; 0xa4; 0x70]%Z.
Proof. vm_compute. reflexivity. Qed.

Example digest_135 :
  List.map F.B8.unsigned (keccak_hash (ascending_bytes 135)) =
  [0xcb; 0xdf; 0xd9; 0xde; 0xe5; 0xfa; 0xad; 0x38;
   0x18; 0xd6; 0xb0; 0x6f; 0x95; 0xa2; 0x19; 0xfd;
   0x29; 0x0b; 0x0e; 0x17; 0x06; 0xf6; 0xa8; 0x2e;
   0x5a; 0x59; 0x5b; 0x9c; 0xe9; 0xfa; 0xca; 0x62]%Z.
Proof. vm_compute. reflexivity. Qed.

Example digest_136 :
  List.map F.B8.unsigned (keccak_hash (ascending_bytes 136)) =
  [0x7c; 0xe7; 0x59; 0xf1; 0xab; 0x7f; 0x9c; 0xe4;
   0x37; 0x71; 0x99; 0x70; 0xc2; 0x6b; 0x0a; 0x66;
   0xff; 0x11; 0xfe; 0x3e; 0x38; 0xe1; 0x7d; 0xf8;
   0x9c; 0xf5; 0xd2; 0x9c; 0x7d; 0x7f; 0x80; 0x7e]%Z.
Proof. vm_compute. reflexivity. Qed.

Example digest_137 :
  List.map F.B8.unsigned (keccak_hash (ascending_bytes 137)) =
  [0xac; 0x73; 0xd4; 0xfa; 0xe6; 0x8b; 0x84; 0x53;
   0xf7; 0x64; 0x00; 0x7c; 0x1a; 0x20; 0xce; 0x95;
   0x99; 0x41; 0x87; 0x86; 0x1f; 0x0c; 0x32; 0x27;
   0xa3; 0xa8; 0xe9; 0x9a; 0x73; 0xa3; 0xb1; 0xdb]%Z.
Proof. vm_compute. reflexivity. Qed.

Definition digest_regions (input input_len out out_len scratch scratch_len : F.I32.int) : Prop :=
  F.in_bounds input input_len /\ F.in_bounds out out_len /\ F.in_bounds scratch scratch_len /\
  F.disjoint input input_len out out_len /\
  F.disjoint input input_len scratch scratch_len /\
  F.disjoint out out_len scratch scratch_len.

Definition permute_import ty := Build_module_import
  (list_byte_of_string "keccak") (list_byte_of_string "keccak_permute") (MID_func ty).

(* The imports [allowed] for hash.halves, with the permutation in place of
   the codec as the required import. *)
Definition digest_interface (m : module) :=
  Forall (allowed m) (mod_imports m) /\
  List.length (List.filter F.is_memory (mod_imports m)) = 1 /\
  (exists ty, In (permute_import ty) (mod_imports m)) /\
  mod_start m = None /\ mod_mems m = [] /\ mod_globals m = [] /\
  mod_tables m = [] /\ mod_datas m = [] /\ mod_elems m = [] /\
  exists own fn,
    F.exported_as "hash_digest" m (N.of_nat (List.length (F.function_imports m)) + own)%N /\
    lookup_N (mod_funcs m) own = Some fn /\
    lookup_N (mod_types m) (modfunc_type fn) = Some F.signature.

Section DigestCalls.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* Resolve every keccak import to the linked permutation provider's export in
   the same store and memory, matching imports to addresses in function-index
   order. *)
Definition digest_linked m km s inst a ma :=
  F.linked "hash_digest" m s inst a ma /\
  exists ki ka, KeccakContract.linked "keccak_permute" km s ki ka ma /\
    Forall2 (fun imp addr => imp_module imp = list_byte_of_string "keccak" -> addr = ka)
      (List.filter (fun imp => negb (F.is_memory imp)) (mod_imports m))
      (firstn (List.length (F.function_imports m)) (inst_funcs inst)).

Definition in_region (x : N) (start len : F.I32.int) : Prop :=
  (F.I32.unsigned start <= Z.of_N x < F.I32.unsigned start + F.I32.unsigned len)%Z.

(* Only [out, out+32) and [scratch, scratch+scratch_len) may differ between s and t. *)
Definition digest_written (ma : memaddr) (input input_len out scratch scratch_len : F.I32.int)
    (s t : store_record) : Prop :=
  s_funcs t = s_funcs s /\ s_tables t = s_tables s /\ s_globals t = s_globals s /\
  s_elems t = s_elems s /\ s_datas t = s_datas s /\
  List.length (s_mems t) = List.length (s_mems s) /\
  (forall other, other <> ma -> lookup_N (s_mems t) other = lookup_N (s_mems s) other) /\
  exists before after bs,
    lookup_N (s_mems s) ma = Some before /\ lookup_N (s_mems t) ma = Some after /\
    meminst_type after = meminst_type before /\
    mem_length after = mem_length before /\
    read_bytes before (Z.to_N (F.I32.unsigned input)) (Z.to_nat (F.I32.unsigned input_len)) = Some bs /\
    List.length bs = Z.to_nat (F.I32.unsigned input_len) /\
    read_bytes after (Z.to_N (F.I32.unsigned out)) digest_bytes = Some (keccak_hash bs) /\
    forall x : N,
      ~ ((F.I32.unsigned out <= Z.of_N x < F.I32.unsigned out + Z.of_nat digest_bytes)%Z) ->
      ~ in_region x scratch scratch_len ->
      mem_lookup x (meminst_data after) = mem_lookup x (meminst_data before).

(* Invalid regions take precedence over short output or short scratch.
   Both error paths leave the entire store unchanged. *)
Definition digest_outcome (ma : memaddr) (input input_len out out_len scratch scratch_len : F.I32.int)
    (s t : store_record) (result : F.I32.int) : Prop :=
  let valid := digest_regions input input_len out out_len scratch scratch_len in
  (~ valid /\ result = F.I32.repr (-2) /\ t = s) \/
  (valid /\ (F.I32.unsigned out_len < Z.of_nat digest_bytes \/
             F.I32.unsigned scratch_len < min_scratch)%Z /\
   result = F.I32.repr (-1) /\ t = s) \/
  (valid /\ (Z.of_nat digest_bytes <= F.I32.unsigned out_len)%Z /\
   (min_scratch <= F.I32.unsigned scratch_len)%Z /\
   result = F.I32.repr (Z.of_nat digest_bytes) /\
   digest_written ma input input_len out scratch scratch_len s t).

Definition digest_correct m km :=
  (exists s inst a ma, digest_linked m km s inst a ma) /\
  forall s inst a ma, digest_linked m km s inst a ma ->
  forall hs caller input input_len out out_len scratch scratch_len,
    KeccakContract.finishes
      (fun final => exists t result,
        final = (hs, t, caller, v_to_e_list [KeccakContract.word result]) /\
        digest_outcome ma input input_len out out_len scratch scratch_len s t result)
      (hs, s, caller,
       v_to_e_list (List.map KeccakContract.word [input; input_len; out; out_len; scratch; scratch_len]) ++
       [AI_invoke a]).
End DigestCalls.

Definition digest (hash_bytes keccak_bytes : list Byte.byte) : Prop :=
  KeccakContract.permute keccak_bytes /\
  exists m km, run_parse_module hash_bytes = Some m /\ run_parse_module keccak_bytes = Some km /\
    digest_interface m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @digest_correct hfc memory runtime m km.

(* No hash milestone uses k_bytes. The replay compiles FieldE.v, which
   names it once field-e.add is proved, so this target has to bind it. *)
Definition accepted (hash_bytes e_bytes keccak_bytes k_bytes : list Byte.byte) :=
  halves hash_bytes e_bytes /\ digest hash_bytes keccak_bytes.
