From Stdlib Require Import List ZArith Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From Specs Require FieldEContract KeccakContract HashContract.
Import ListNotations.
Local Open Scope list_scope.
Module F := FieldEContract.

(* Each four-byte request is little-endian. All ones requests one
   front scalar. Every other value requests that many bytes at the back. *)
Definition scalar := 4294967295%Z.
Inductive token := Front (x : F.E) | Back (payload : list F.B8.int).
Inductive reading := Complete (trace : list token) | ProofExhausted | ProofNotConsumed.
Definition record_token t result :=
  match result with
  | Complete ts => Complete (t :: ts)
  | error => error
  end.

(* Both cursors operate on the same remaining interval. A failed walk
   exposes no partial scalar or earlier token. *)
Fixpoint walk (plan proof : list F.B8.int) {struct plan} : reading :=
  match plan with
  | [] => match proof with [] => Complete [] | _ => ProofNotConsumed end
  | a :: b :: c :: d :: rest =>
      let n := F.join [a;b;c;d] in
      if Z.eqb n scalar then
        match F.decode (firstn 24 proof) with
        | Some x => record_token (Front x) (walk rest (skipn 24 proof))
        | None => ProofExhausted
        end
      else if Z.leb n (Z.of_nat (List.length proof)) then
        let cut := List.length proof - Z.to_nat n in
        record_token (Back (skipn cut proof)) (walk rest (firstn cut proof))
      else ProofExhausted
  | _ => ProofExhausted (* excluded by the ABI length check *)
  end.

Definition encode_token t := match t with Front x => F.encode x | Back bs => bs end.
Definition response plan proof :=
  match walk plan proof with
  | Complete ts => F.B8.repr 0 :: flat_map encode_token ts
  | ProofExhausted => [F.B8.repr 1]
  | ProofNotConsumed => [F.B8.repr 2]
  end.

Example interleaved :
  let bs := List.map (fun i => F.B8.repr (Z.of_nat i)) (seq 0 27) in
  List.map F.B8.unsigned (response (F.split 4 2 ++ F.split 4 scalar ++ F.split 4 1) bs) =
    [0;25;26]%Z ++ List.map Z.of_nat (seq 0 25).
Proof. vm_compute. reflexivity. Qed.
Example crossing :
  walk (F.split 4 1 ++ F.split 4 scalar) F.ascending = ProofExhausted.
Proof. reflexivity. Qed.
Example trailing :
  walk (F.split 4 scalar) (F.ascending ++ [F.B8.repr 0]) = ProofNotConsumed.
Proof. reflexivity. Qed.

Definition signature := Tf [F.i32; F.i32; F.i32; F.i32; F.i32; F.i32; F.i32; F.i32] [F.i32].
Definition regions (p l cmds len out n r k : F.I32.int) :=
  (F.I32.unsigned len mod 4 = 0)%Z /\
  F.in_bounds p l /\ F.in_bounds cmds len /\ F.in_bounds out n /\ F.in_bounds r k /\
  F.disjoint p l cmds len /\ F.disjoint p l out n /\ F.disjoint p l r k /\
  F.disjoint cmds len out n /\ F.disjoint cmds len r k /\ F.disjoint out n r k.

(* Adapted from hash.halves. Future challenge and digest imports have
   arbitrary typed behavior for the cursor obligation. *)
Definition allowed (i : module_import) :=
  i = F.memory_import \/ exists ty, imp_desc i = MID_func ty /\
    ((imp_module i = list_byte_of_string "field-e" /\ imp_name i = list_byte_of_string "e_codec") \/
     imp_module i = list_byte_of_string "hash" \/ imp_module i = list_byte_of_string "keccak").

Definition codec_import ty := Build_module_import
  (list_byte_of_string "field-e") (list_byte_of_string "e_codec") (MID_func ty).

Definition interface (m : module) :=
  Forall allowed (mod_imports m) /\
  List.length (List.filter F.is_memory (mod_imports m)) = 1 /\
  (exists ty, In (codec_import ty) (mod_imports m) /\ lookup_N (mod_types m) ty = Some F.signature) /\
  mod_start m = None /\ mod_mems m = [] /\ mod_globals m = [] /\
  mod_tables m = [] /\ mod_datas m = [] /\ mod_elems m = [] /\
  exists own fn,
    F.exported_as "transcript_cursor" m (N.of_nat (List.length (F.function_imports m)) + own)%N /\
    lookup_N (mod_funcs m) own = Some fn /\
    lookup_N (mod_types m) (modfunc_type fn) = Some signature.

Section Calls.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* F.linked checks function types, native bodies, exports and the shared
   memory. Match import names to addresses in function-index order. *)
Definition linked m em s inst a ma :=
  F.linked "transcript_cursor" m s inst a ma /\
  exists ei ea, F.linked "e_codec" em s ei ea ma /\
    Forall2 (fun imp addr => imp_module imp = list_byte_of_string "field-e" -> addr = ea)
      (List.filter (fun imp => negb (F.is_memory imp)) (mod_imports m))
      (firstn (List.length (F.function_imports m)) (inst_funcs inst)).

Definition written (ma : memaddr) (out : F.I32.int) (answer : list F.B8.int) (s t : store_record) :=
  s_funcs t = s_funcs s /\ s_tables t = s_tables s /\ s_globals t = s_globals s /\
  s_elems t = s_elems s /\ s_datas t = s_datas s /\
  List.length (s_mems t) = List.length (s_mems s) /\
  (forall other, other <> ma -> lookup_N (s_mems t) other = lookup_N (s_mems s) other) /\
  exists before after,
    lookup_N (s_mems s) ma = Some before /\ lookup_N (s_mems t) ma = Some after /\
    meminst_type after = meminst_type before /\ mem_length after = mem_length before /\
    read_bytes after (Z.to_N (F.I32.unsigned out)) (List.length answer) = Some answer /\
    forall x : N,
      (Z.of_N x < F.I32.unsigned out \/
       F.I32.unsigned out + Z.of_nat (List.length answer) <= Z.of_N x)%Z ->
      mem_lookup x (meminst_data after) = mem_lookup x (meminst_data before).

Definition outcome ma p l cmds len out n r k s t result :=
  let valid := regions p l cmds len out n r k in
  (~ valid /\ result = F.I32.repr (-2) /\ t = s) \/
  (valid /\ exists m proof plan,
    lookup_N (s_mems s) ma = Some m /\
    read_bytes m (Z.to_N (F.I32.unsigned p)) (Z.to_nat (F.I32.unsigned l)) = Some proof /\
    read_bytes m (Z.to_N (F.I32.unsigned cmds)) (Z.to_nat (F.I32.unsigned len)) = Some plan /\
    List.length proof = Z.to_nat (F.I32.unsigned l) /\
    List.length plan = Z.to_nat (F.I32.unsigned len) /\
    let answer := response plan proof in
    let size := Z.of_nat (List.length answer) in
    let fits := (size <= F.I32.unsigned n /\ size < 2^31)%Z in
    ((~ fits /\ result = F.I32.repr (-1) /\ t = s) \/
     (fits /\ result = F.I32.repr size /\ written ma out answer s t))).

Definition correct m em :=
  (exists s inst a ma, linked m em s inst a ma) /\
  forall s inst a ma, linked m em s inst a ma ->
  forall hs caller p l cmds len out n r k,
    F.finishes
      (fun final => exists t result,
        final = (hs, t, caller, v_to_e_list [F.word result]) /\
        outcome ma p l cmds len out n r k s t result)
      (hs, s, caller, v_to_e_list (List.map F.word [p; l; cmds; len; out; n; r; k]) ++ [AI_invoke a]).
End Calls.

Definition cursor (transcript_bytes e_bytes : list Byte.byte) : Prop :=
  F.codec e_bytes /\
  exists m em, run_parse_module transcript_bytes = Some m /\ run_parse_module e_bytes = Some em /\
    interface m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @correct hfc memory runtime m em.

Module Kec := KeccakContract.
Module H := HashContract.

(* The no-grind fragment of Lean's Sponge. A fifth observation duplexes
   the four waiting values before joining the new queue. *)
Record Sponge := { lanes : list F.I64.int; pending : list F.E }.
Definition permute_lanes a := fold_left Kec.round Kec.rc a.
Definition seed (bs : list F.B8.int) :=
  {| lanes := permute_lanes (Kec.decode (firstn 64 bs ++ repeat (F.B8.repr 0) 136));
     pending := [] |}.
Definition tagged x := [F.c0 x; F.c1 x; F.c2 x; F.I64.one].
Definition duplex_input s :=
  firstn 16 (flat_map tagged (pending s) ++ repeat F.I64.zero 16) ++ skipn 16 (lanes s).
Definition duplex s := {| lanes := permute_lanes (duplex_input s); pending := [] |}.
Definition observe s x :=
  let t := if Nat.eqb (List.length (pending s)) 4 then duplex s else s in
  {| lanes := lanes t; pending := pending t ++ [x] |}.
Definition challenge a :=
  let w := Kec.lane a in
  {| F.c0 := F.I64.xor (w 0) (w 3); F.c1 := F.I64.xor (w 1) (w 3); F.c2 := w 2 |}.
Definition sample s := let t := duplex s in (challenge (lanes t), t).

(* One 40-byte record per step. The tag is a full little-endian u64.
   None means malformed framing or an unknown command. *)
Fixpoint trace (count : nat) (bs : list F.B8.int) (s : Sponge) : option (list F.B8.int) :=
  match count with
  | O => Some []
  | S n =>
    let payload := skipn 8 bs in
    let rest := skipn 40 bs in
    match F.join (firstn 8 bs) with
    | 0%Z => let '(x,t) := sample s in
        option_map (fun tail => F.encode x ++ tail) (trace n rest t)
    | 1%Z => match F.decode (firstn 24 payload) with
             | Some x => trace n rest (observe s x)
             | None => None
             end
    | 2%Z => trace n rest (observe (observe s (H.half payload 0)) (H.half payload 2))
    | _ => None
    end
  end.
Definition run_trace (bs : list F.B8.int) :=
  let rest := skipn 64 bs in
  if andb (Nat.leb 64 (List.length bs)) (Nat.eqb (List.length rest mod 40) 0)
  then trace (List.length rest / 40) rest (seed bs) else None.

Example overwrite :
  let s := {| lanes := repeat (F.I64.repr 9) 25; pending := [F.ordered] |} in
  duplex_input s = [F.c0 F.ordered; F.c1 F.ordered; F.c2 F.ordered; F.I64.one] ++
    repeat F.I64.zero 12 ++ repeat (F.I64.repr 9) 9.
Proof. reflexivity. Qed.
Example challenge_order :
  List.map F.I64.unsigned
    (firstn 3 (tagged (challenge (List.map F.I64.repr [1;2;3;5]%Z)))) = [4;7;3]%Z.
Proof. vm_compute. reflexivity. Qed.

(* Pinned Rust Transcript on seed bytes 0..63, three scalars and a
   digest (64..167). Its high half crosses the rate boundary. *)
Example digest_crossing :
  let bytes := fun i n => List.map (fun j => F.B8.repr (Z.of_nat j)) (seq i n) in
  let scalar_record := fun i => F.split 8 1 ++ bytes i 24 ++ F.split 8 0 in
  let input := bytes 0 64 ++ scalar_record 64 ++ scalar_record 88 ++ scalar_record 112 ++
               F.split 8 2 ++ bytes 136 32 ++ repeat (F.B8.repr 0) 80 in
  option_map (List.map F.B8.unsigned) (run_trace input) =
    Some (List.map F.B8.unsigned (flat_map (F.split 8)
      [0xd3d0b763db43ac26; 0x2c3ce140b5fc0dcc; 0x02e6bf7c9c8c35da;
       0xb9bc28fd7a731f5f; 0xd4ed018397f749db; 0x0ef8a2f398a78683]%Z)).
Proof. vm_compute. reflexivity. Qed.

Definition sponge_regions (p l q n r k : F.I32.int) :=
  F.in_bounds p l /\ F.in_bounds q n /\ F.in_bounds r k /\
  F.disjoint p l q n /\ F.disjoint p l r k /\ F.disjoint q n r k.

Definition provider (name label : string) ty :=
  Build_module_import (list_byte_of_string name) (list_byte_of_string label) (MID_func ty).
Definition sponge_interface (m : module) :=
  Forall (fun i => i = F.memory_import \/ exists ty,
    lookup_N (mod_types m) ty = Some F.signature /\
    (i = provider "keccak" "keccak_permute" ty \/ i = provider "hash" "hash_halves" ty \/
     i = provider "field-e" "e_codec" ty)) (mod_imports m) /\
  List.length (List.filter F.is_memory (mod_imports m)) = 1 /\
  (exists ty, In (provider "keccak" "keccak_permute" ty) (mod_imports m)) /\
  (exists ty, In (provider "hash" "hash_halves" ty) (mod_imports m)) /\
  mod_start m = None /\ mod_mems m = [] /\ mod_globals m = [] /\
  mod_tables m = [] /\ mod_datas m = [] /\ mod_elems m = [] /\
  exists own fn,
    F.exported_as "transcript_sponge" m (N.of_nat (List.length (F.function_imports m)) + own)%N /\
    lookup_N (mod_funcs m) own = Some fn /\
    lookup_N (mod_types m) (modfunc_type fn) = Some F.signature.

Section SpongeCalls.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* All imports of a provider resolve to the same address, including
   the codec reached through hash and any permutation used by hash. *)
Definition addresses (m : module) (inst : moduleinst) ea ka ha :=
  Forall2 (fun imp addr =>
    (imp_module imp = list_byte_of_string "field-e" -> addr = ea) /\
    (imp_module imp = list_byte_of_string "keccak" -> addr = ka) /\
    (imp_module imp = list_byte_of_string "hash" -> addr = ha))
    (List.filter (fun imp => negb (F.is_memory imp)) (mod_imports m))
    (firstn (List.length (F.function_imports m)) (inst_funcs inst)).
Definition sponge_linked m em km hm s inst a ma :=
  F.linked "transcript_sponge" m s inst a ma /\
  exists ei ea ki ka hi ha,
    F.linked "e_codec" em s ei ea ma /\
    Kec.linked "keccak_permute" km s ki ka ma /\
    F.linked "hash_halves" hm s hi ha ma /\
    addresses hm hi ea ka ha /\ addresses m inst ea ka ha.

Definition sponge_written (ma : memaddr) (q r k : F.I32.int) (answer : list F.B8.int)
    (s t : store_record) :=
  s_funcs t = s_funcs s /\ s_tables t = s_tables s /\ s_globals t = s_globals s /\
  s_elems t = s_elems s /\ s_datas t = s_datas s /\
  List.length (s_mems t) = List.length (s_mems s) /\
  (forall other, other <> ma -> lookup_N (s_mems t) other = lookup_N (s_mems s) other) /\
  exists before after,
    lookup_N (s_mems s) ma = Some before /\ lookup_N (s_mems t) ma = Some after /\
    meminst_type after = meminst_type before /\ mem_length after = mem_length before /\
    read_bytes after (Z.to_N (F.I32.unsigned q)) (List.length answer) = Some answer /\
    forall x : N,
      (Z.of_N x < F.I32.unsigned q \/
       F.I32.unsigned q + Z.of_nat (List.length answer) <= Z.of_N x)%Z ->
      (Z.of_N x < F.I32.unsigned r \/ F.I32.unsigned r + F.I32.unsigned k <= Z.of_N x)%Z ->
      mem_lookup x (meminst_data after) = mem_lookup x (meminst_data before).

Definition sponge_outcome ma p l q n r k s t result :=
  let valid := sponge_regions p l q n r k in
  (~ valid /\ result = F.I32.repr (-2) /\ t = s) \/
  (valid /\ exists m bs,
    lookup_N (s_mems s) ma = Some m /\
    read_bytes m (Z.to_N (F.I32.unsigned p)) (Z.to_nat (F.I32.unsigned l)) = Some bs /\
    List.length bs = Z.to_nat (F.I32.unsigned l) /\
    match run_trace bs with
    | None => result = F.I32.repr (-2) /\ t = s
    | Some answer =>
      let size := Z.of_nat (List.length answer) in
      let fits := (size <= F.I32.unsigned n /\ size < 2^31 /\ 448 <= F.I32.unsigned k)%Z in
      (~ fits /\ result = F.I32.repr (-1) /\ t = s) \/
      (fits /\ result = F.I32.repr size /\ sponge_written ma q r k answer s t)
    end).

Definition sponge_correct m em km hm :=
  (exists s inst a ma, sponge_linked m em km hm s inst a ma) /\
  forall s inst a ma, sponge_linked m em km hm s inst a ma ->
  forall hs caller p l q n r k,
    F.finishes
      (fun final => exists t result,
        final = (hs, t, caller, v_to_e_list [F.word result]) /\
        sponge_outcome ma p l q n r k s t result)
      (hs, s, caller, v_to_e_list (List.map F.word [p; l; q; n; r; k]) ++ [AI_invoke a]).
End SpongeCalls.

Definition sponge (transcript_bytes e_bytes keccak_bytes hash_bytes : list Byte.byte) : Prop :=
  Kec.permute keccak_bytes /\ H.halves hash_bytes e_bytes /\
  exists m em km hm,
    run_parse_module transcript_bytes = Some m /\ run_parse_module e_bytes = Some em /\
    run_parse_module keccak_bytes = Some km /\ run_parse_module hash_bytes = Some hm /\
    sponge_interface m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @sponge_correct hfc memory runtime m em km hm.

Definition accepted transcript_bytes e_bytes keccak_bytes hash_bytes :=
  cursor transcript_bytes e_bytes /\ sponge transcript_bytes e_bytes keccak_bytes hash_bytes.
