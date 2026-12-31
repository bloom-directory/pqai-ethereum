From Stdlib Require Import List ZArith Lia Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From Specs Require FieldKContract.
Import ListNotations.
Module I32 := Wasm_int.Int32.
Module I64 := Wasm_int.Int64.
Module B8 := Integers.Byte.

(* An element c0 + c1 y + c2 y^2 of K[y] / (y^3 + y + 1). Every triple of
   64-bit patterns is an element, so decoding 24 bytes cannot be rejected. *)
Record E := { c0 : I64.int; c1 : I64.int; c2 : I64.int }.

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

Definition encode (e : E) : list B8.int :=
  split 8 (I64.unsigned (c0 e)) ++ split 8 (I64.unsigned (c1 e)) ++
  split 8 (I64.unsigned (c2 e)).
Definition limb (bs : list B8.int) (i : nat) : I64.int :=
  I64.repr (join (firstn 8 (skipn (8 * i) bs))).
Definition decode (bs : list B8.int) : option E :=
  if Nat.eqb (List.length bs) 24
  then Some {| c0 := limb bs 0; c1 := limb bs 1; c2 := limb bs 2 |}
  else None.

(* These pin byte order and limb order, which the composed export cannot
   show. Bytes 0, 1, ..., 23 are the limbs written below. *)
Definition ascending := List.map (fun n => B8.repr (Z.of_nat n)) (seq 0 24).
Definition ordered :=
  {| c0 := I64.repr 0x0706050403020100; c1 := I64.repr 0x0f0e0d0c0b0a0908;
     c2 := I64.repr 0x1716151413121110 |}.
Example encode_order : List.map B8.unsigned (encode ordered) = List.map B8.unsigned ascending.
Proof. vm_compute. reflexivity. Qed.
Example decode_order :
  option_map (fun e => (I64.unsigned (c0 e), I64.unsigned (c1 e), I64.unsigned (c2 e)))
    (decode ascending) =
  Some (0x0706050403020100, 0x0f0e0d0c0b0a0908, 0x1716151413121110)%Z.
Proof. vm_compute. reflexivity. Qed.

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
  I32.unsigned input_len = 24%Z /\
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

(* Function imports come before the module's own functions in the index space. *)
Definition function_import (i : module_import) : list typeidx :=
  match imp_desc i with MID_func ty => [ty] | _ => [] end.
Definition function_imports (m : module) := flat_map function_import (mod_imports m).

(* The shared memory is imported exactly once. Later milestones may import
   functions from field-k and add their own types, functions and exports. *)
Definition memory_import := Build_module_import
  (list_byte_of_string "env") (list_byte_of_string "memory") (MID_mem limits4G).
Definition permitted_import (i : module_import) : Prop :=
  i = memory_import \/
  imp_module i = list_byte_of_string "field-k" /\ exists ty, imp_desc i = MID_func ty.
Definition is_memory (i : module_import) : bool :=
  match imp_desc i with MID_mem _ => true | _ => false end.

Definition interface_for ty (label : string) (m : module) : Prop :=
  Forall permitted_import (mod_imports m) /\
  List.length (List.filter is_memory (mod_imports m)) = 1 /\
  mod_start m = None /\ mod_mems m = [] /\ mod_globals m = [] /\
  mod_tables m = [] /\ mod_datas m = [] /\ mod_elems m = [] /\
  exists own fn,
    exported_as label m (N.of_nat (List.length (function_imports m)) + own)%N /\
    lookup_N (mod_funcs m) own = Some fn /\
    lookup_N (mod_types m) (modfunc_type fn) = Some ty.

Definition interface := interface_for signature.

Section Calls.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* a is the exported function and ma the shared 4 GiB memory. Imported
   functions have their declared types and otherwise arbitrary behaviour. *)
Definition linked (label : string) (m : module) (s : store_record) (inst : moduleinst)
    (a : funcaddr) (ma : memaddr) :=
  inst_types inst = mod_types m /\
  (exists imported own, inst_funcs inst = imported ++ own /\
    Forall2 (fun ty addr => exists fn,
      lookup_N (s_funcs s) addr = Some fn /\
      lookup_N (mod_types m) ty = Some (cl_type fn))
      (function_imports m) imported /\
    Forall2 (fun fn addr => exists ty,
      lookup_N (mod_types m) (modfunc_type fn) = Some ty /\
      lookup_N (s_funcs s) addr = Some (FC_func_native ty inst fn))
      (mod_funcs m) own) /\
  inst_mems inst = [ma] /\
  (exists mem, lookup_N (s_mems s) ma = Some mem /\
    meminst_type mem = limits4G /\ mem_length mem = (2^32)%N) /\
  exists i, exported_as label m i /\ lookup_N (inst_funcs inst) i = Some a.

(* Only the 24 bytes at out may differ between s and t. The input is read
   from the initial memory, decoded and encoded again. *)
Definition written (ma : memaddr) (input out : I32.int) (s t : store_record) : Prop :=
  s_funcs t = s_funcs s /\ s_tables t = s_tables s /\ s_globals t = s_globals s /\
  s_elems t = s_elems s /\ s_datas t = s_datas s /\
  List.length (s_mems t) = List.length (s_mems s) /\
  (forall other, other <> ma -> lookup_N (s_mems t) other = lookup_N (s_mems s) other) /\
  exists before after bs e,
    lookup_N (s_mems s) ma = Some before /\ lookup_N (s_mems t) ma = Some after /\
    meminst_type after = meminst_type before /\
    mem_length after = mem_length before /\
    read_bytes before (Z.to_N (I32.unsigned input)) 24 = Some bs /\
    decode bs = Some e /\
    read_bytes after (Z.to_N (I32.unsigned out)) 24 = Some (encode e) /\
    forall x : N,
      (Z.of_N x < I32.unsigned out \/ I32.unsigned out + 24 <= Z.of_N x)%Z ->
      mem_lookup x (meminst_data after) = mem_lookup x (meminst_data before).

(* Invalid regions take precedence over a short output. Both leave the
   whole store unchanged. *)
Definition outcome (ma : memaddr) (input input_len out out_len scratch scratch_len : I32.int)
    (s t : store_record) (result : I32.int) : Prop :=
  let valid := regions input input_len out out_len scratch scratch_len in
  (~ valid /\ result = I32.repr (-2) /\ t = s) \/
  (valid /\ (I32.unsigned out_len < 24)%Z /\ result = I32.repr (-1) /\ t = s) \/
  (valid /\ (24 <= I32.unsigned out_len)%Z /\ result = I32.repr 24 /\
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

Definition codec (bytes : list Byte.byte) : Prop :=
  exists m, run_parse_module bytes = Some m /\ interface "e_codec" m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @correct hfc memory runtime "e_codec" m.

(* Addition in E has no cross-coefficient carries or reduction. *)
Definition sum (x y : E) : E :=
  {| c0 := FieldKContract.sum (c0 x) (c0 y);
     c1 := FieldKContract.sum (c1 x) (c1 y);
     c2 := FieldKContract.sum (c2 x) (c2 y) |}.

Example sum_cancels :
  List.map B8.unsigned (encode (sum ordered ordered)) = repeat 0%Z 24.
Proof. vm_compute. reflexivity. Qed.

Definition add_signature := Tf [i32; i32; i32; i32; i32; i32; i32; i32] [i32].
Definition add_regions (p pl q ql out n scratch k : I32.int) :=
  regions p pl out n scratch k /\ regions q ql out n scratch k /\ disjoint p pl q ql.

Definition k_add_import ty := Build_module_import
  (list_byte_of_string "field-k") (list_byte_of_string "k_add") (MID_func ty).

Section Addition.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* The codec's linked predicate already checks the import types and the
   local functions. Resolve names in the same order as the function indices,
   using one K instance in the same store for every imported function. *)
Definition add_linked m km s inst a ma :=
  linked "e_add" m s inst a ma /\
  exists ki ka,
    FieldKContract.linked "k_add" km s ki ka /\
    Forall2 (fun imp addr =>
      (exists i, In (Build_module_export (imp_name imp) (MED_func i)) (mod_exports km) /\
                 lookup_N (inst_funcs ki) i = Some addr) /\
      (imp_name imp = list_byte_of_string "k_add" -> addr = ka))
      (List.filter (fun imp => negb (is_memory imp)) (mod_imports m))
      (firstn (List.length (function_imports m)) (inst_funcs inst)).

Definition add_written (ma : memaddr) (p q out : I32.int) (s t : store_record) : Prop :=
  s_funcs t = s_funcs s /\ s_tables t = s_tables s /\ s_globals t = s_globals s /\
  s_elems t = s_elems s /\ s_datas t = s_datas s /\
  List.length (s_mems t) = List.length (s_mems s) /\
  (forall other, other <> ma -> lookup_N (s_mems t) other = lookup_N (s_mems s) other) /\
  exists before after xs ys x y,
    lookup_N (s_mems s) ma = Some before /\ lookup_N (s_mems t) ma = Some after /\
    meminst_type after = meminst_type before /\
    mem_length after = mem_length before /\
    read_bytes before (Z.to_N (I32.unsigned p)) 24 = Some xs /\
    read_bytes before (Z.to_N (I32.unsigned q)) 24 = Some ys /\
    decode xs = Some x /\ decode ys = Some y /\
    read_bytes after (Z.to_N (I32.unsigned out)) 24 = Some (encode (sum x y)) /\
    forall i : N,
      (Z.of_N i < I32.unsigned out \/ I32.unsigned out + 24 <= Z.of_N i)%Z ->
      mem_lookup i (meminst_data after) = mem_lookup i (meminst_data before).

Definition add_outcome ma p pl q ql out n scratch k s t result :=
  let valid := add_regions p pl q ql out n scratch k in
  (~ valid /\ result = I32.repr (-2) /\ t = s) \/
  (valid /\ (I32.unsigned n < 24)%Z /\ result = I32.repr (-1) /\ t = s) \/
  (valid /\ (24 <= I32.unsigned n)%Z /\ result = I32.repr 24 /\
   add_written ma p q out s t).

Definition add_correct m km :=
  (exists s inst a ma, add_linked m km s inst a ma) /\
  forall s inst a ma, add_linked m km s inst a ma ->
  forall hs caller p pl q ql out n scratch k,
    finishes
      (fun final => exists t result,
        final = (hs, t, caller, v_to_e_list [word result]) /\
        add_outcome ma p pl q ql out n scratch k s t result)
      (hs, s, caller,
       v_to_e_list (List.map word [p; pl; q; ql; out; n; scratch; k]) ++ [AI_invoke a]).
End Addition.

Definition add (e_bytes k_bytes : list Byte.byte) : Prop :=
  FieldKContract.add k_bytes /\
  exists m km, run_parse_module e_bytes = Some m /\ run_parse_module k_bytes = Some km /\
    interface_for add_signature "e_add" m /\
    (exists ty, In (k_add_import ty) (mod_imports m) /\
                lookup_N (mod_types m) ty = Some FieldKContract.signature) /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @add_correct hfc memory runtime m km.

(* Multiplication in E. Collect the coefficient products by degree, d0 for
   y^0 up to d4 for y^4. Then y^3 = y + 1 and y^4 = y^2 + y fold d3 and d4
   back into three coefficients. All sums and products here are those of K.
   Rust returns this element from Mul for E and from Scaled::mul. *)
Section Product.
Local Infix "+" := FieldKContract.sum.
Local Infix "*" := FieldKContract.product.

Definition product (a b : E) : E :=
  let d0 := c0 a * c0 b in
  let d1 := c0 a * c1 b + c1 a * c0 b in
  let d2 := c0 a * c2 b + c1 a * c1 b + c2 a * c0 b in
  let d3 := c1 a * c2 b + c2 a * c1 b in
  let d4 := c2 a * c2 b in
  {| c0 := d0 + d3; c1 := d1 + d3 + d4; c2 := d2 + d4 |}.

(* K embeds as the constant coefficient, as in From<K>. Scaling, Mul<K> in
   Rust, multiplies each coefficient by one element of K. *)
Definition embed (k : I64.int) : E := {| c0 := k; c1 := I64.zero; c2 := I64.zero |}.
Definition scale (a : E) (k : I64.int) : E :=
  {| c0 := c0 a * k; c1 := c1 a * k; c2 := c2 a * k |}.

(* So scaling needs no export of its own. *)
Lemma product_embed a k : product a (embed k) = scale a k.
Proof.
  assert (mul0 : forall x, x * I64.zero = I64.zero).
  { intro x. unfold FieldKContract.product. change (I64.unsigned I64.zero) with 0%Z.
    apply (f_equal I64.repr). generalize (I64.unsigned x), 64.
    intros z n. revert z. induction n; intro z; [reflexivity | exact (IHn _)]. }
  assert (add0 : forall x, x + I64.zero = x).
  { intro x. unfold FieldKContract.sum. change (I64.unsigned I64.zero) with 0%Z.
    rewrite Z.lxor_0_r. apply I64.repr_unsigned. }
  assert (zero_add : forall x, I64.zero + x = x).
  { intro x. unfold FieldKContract.sum. change (I64.unsigned I64.zero) with 0%Z.
    rewrite Z.lxor_0_l. apply I64.repr_unsigned. }
  unfold product, embed, scale. cbn [c0 c1 c2].
  now rewrite !mul0, !add0, !zero_add.
Qed.
End Product.

(* An embedded element is its eight bytes and then sixteen zeros. *)
Example embed_order k :
  encode (embed k) = split 8 (I64.unsigned k) ++ repeat B8.zero 16.
Proof. reflexivity. Qed.

Definition element (x0 x1 x2 : Z) : E :=
  {| c0 := I64.repr x0; c1 := I64.repr x1; c2 := I64.repr x2 |}.
Definition limbs (e : E) := (I64.unsigned (c0 e), I64.unsigned (c1 e), I64.unsigned (c2 e)).

(* Row i, column j is y^i times y^j. The last row starts at y^2, then has
   y^3 = 1 + y and y^4 = y + y^2. *)
Example powers_of_y :
  let basis := [element 1 0 0; element 0 1 0; element 0 0 1] in
  List.map (fun a => List.map (fun b => limbs (product a b)) basis) basis =
  [[(1, 0, 0); (0, 1, 0); (0, 0, 1)];
   [(0, 1, 0); (0, 0, 1); (1, 1, 0)];
   [(0, 0, 1); (1, 1, 0); (0, 1, 1)]]%Z.
Proof. vm_compute. reflexivity. Qed.

(* The first reference vector in the tests of the pinned Rust source. *)
Example reference_vector :
  limbs (product (element 0x950e87d7f5606615 0x2c61275c9e6b6cf8 0x1f00bca0042db923)
                 (element 0x6dbca290a9eab706 0x4c10a4fe30cffdda 0xf26fff4cc4fd394d)) =
  (0x888a0fc35abaf5f6, 0x68a84cbc132b0649, 0x9fdeaf613003cabe)%Z.
Proof. vm_compute. reflexivity. Qed.

(* Both operations take two elements and return one. *)
Definition mul_signature := add_signature.
Definition mul_regions := add_regions.

Definition k_mul_import ty := Build_module_import
  (list_byte_of_string "field-k") (list_byte_of_string "k_mul") (MID_func ty).

Section Multiplication.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* The same resolution as add_linked, with k_mul as the linked export. *)
Definition mul_linked m km s inst a ma :=
  linked "e_mul" m s inst a ma /\
  exists ki ka,
    FieldKContract.linked "k_mul" km s ki ka /\
    Forall2 (fun imp addr =>
      (exists i, In (Build_module_export (imp_name imp) (MED_func i)) (mod_exports km) /\
                 lookup_N (inst_funcs ki) i = Some addr) /\
      (imp_name imp = list_byte_of_string "k_mul" -> addr = ka))
      (List.filter (fun imp => negb (is_memory imp)) (mod_imports m))
      (firstn (List.length (function_imports m)) (inst_funcs inst)).

Definition mul_written (ma : memaddr) (p q out : I32.int) (s t : store_record) : Prop :=
  s_funcs t = s_funcs s /\ s_tables t = s_tables s /\ s_globals t = s_globals s /\
  s_elems t = s_elems s /\ s_datas t = s_datas s /\
  List.length (s_mems t) = List.length (s_mems s) /\
  (forall other, other <> ma -> lookup_N (s_mems t) other = lookup_N (s_mems s) other) /\
  exists before after xs ys x y,
    lookup_N (s_mems s) ma = Some before /\ lookup_N (s_mems t) ma = Some after /\
    meminst_type after = meminst_type before /\
    mem_length after = mem_length before /\
    read_bytes before (Z.to_N (I32.unsigned p)) 24 = Some xs /\
    read_bytes before (Z.to_N (I32.unsigned q)) 24 = Some ys /\
    decode xs = Some x /\ decode ys = Some y /\
    read_bytes after (Z.to_N (I32.unsigned out)) 24 = Some (encode (product x y)) /\
    forall i : N,
      (Z.of_N i < I32.unsigned out \/ I32.unsigned out + 24 <= Z.of_N i)%Z ->
      mem_lookup i (meminst_data after) = mem_lookup i (meminst_data before).

Definition mul_outcome ma p pl q ql out n scratch k s t result :=
  let valid := mul_regions p pl q ql out n scratch k in
  (~ valid /\ result = I32.repr (-2) /\ t = s) \/
  (valid /\ (I32.unsigned n < 24)%Z /\ result = I32.repr (-1) /\ t = s) \/
  (valid /\ (24 <= I32.unsigned n)%Z /\ result = I32.repr 24 /\
   mul_written ma p q out s t).

Definition mul_correct m km :=
  (exists s inst a ma, mul_linked m km s inst a ma) /\
  forall s inst a ma, mul_linked m km s inst a ma ->
  forall hs caller p pl q ql out n scratch k,
    finishes
      (fun final => exists t result,
        final = (hs, t, caller, v_to_e_list [word result]) /\
        mul_outcome ma p pl q ql out n scratch k s t result)
      (hs, s, caller,
       v_to_e_list (List.map word [p; pl; q; ql; out; n; scratch; k]) ++ [AI_invoke a]).
End Multiplication.

Definition mul (e_bytes k_bytes : list Byte.byte) : Prop :=
  FieldKContract.mul k_bytes /\
  exists m km, run_parse_module e_bytes = Some m /\ run_parse_module k_bytes = Some km /\
    interface_for mul_signature "e_mul" m /\
    (exists ty, In (k_mul_import ty) (mod_imports m) /\
                lookup_N (mod_types m) ty = Some FieldKContract.signature) /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @mul_correct hfc memory runtime m km.

(* Powers of a, multiplied up from one, so a^0 = 1 for every a, zero
   included. Rust computes one power by squaring in E::pow and a list of
   them by repeated multiplication in powers. Multiplication in E is
   associative, so both give these elements. *)
Fixpoint power (a : E) (n : nat) : E :=
  match n with
  | O => embed I64.one
  | S n => product (power a n) a
  end.

(* y has order seven. *)
Example cycle_of_y :
  List.map (fun n => limbs (power (element 0 1 0) n)) (seq 0 8) =
  [(1, 0, 0); (0, 1, 0); (0, 0, 1); (1, 1, 0);
   (0, 1, 1); (1, 1, 1); (1, 0, 1); (1, 0, 0)]%Z.
Proof. vm_compute. reflexivity. Qed.
(* 0^0 is one. *)
Example powers_of_zero :
  List.map (fun n => limbs (power (element 0 0 0) n)) (seq 0 3) =
  [(1, 0, 0); (0, 0, 0); (0, 0, 0)]%Z.
Proof. vm_compute. reflexivity. Qed.
(* x^64 folds back to x^4 + x^3 + x + 1. *)
Example powers_of_x :
  List.map (fun n => limbs (power (element 2 0 0) n)) [63; 64] =
  [(2^63, 0, 0); (27, 0, 0)]%Z.
Proof. vm_compute. reflexivity. Qed.

(* The square of the first reference vector in the pinned Rust source. *)
Example reference_square :
  limbs (power (element 0x950e87d7f5606615 0x2c61275c9e6b6cf8 0x1f00bca0042db923) 2) =
  (0x8fba131ad5d46b8c, 0x1c170457f537a805, 0x3632cc098ca15135)%Z.
Proof. vm_compute. reflexivity. Qed.

(* The second input is a range: the first exponent and the count, each a
   little-endian word. *)
Definition powers_signature := add_signature.
Definition powers_regions (p pl q ql out n scratch k : I32.int) :=
  regions p pl out n scratch k /\
  I32.unsigned ql = 16%Z /\ in_bounds q ql /\
  disjoint q ql out n /\ disjoint q ql scratch k /\ disjoint p pl q ql.

Definition k_square_import ty := Build_module_import
  (list_byte_of_string "field-k") (list_byte_of_string "k_square") (MID_func ty).

Section Powers.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* The same resolution as add_linked, with k_square as the linked export. *)
Definition powers_linked m km s inst a ma :=
  linked "e_powers" m s inst a ma /\
  exists ki ka,
    FieldKContract.linked "k_square" km s ki ka /\
    Forall2 (fun imp addr =>
      (exists i, In (Build_module_export (imp_name imp) (MED_func i)) (mod_exports km) /\
                 lookup_N (inst_funcs ki) i = Some addr) /\
      (imp_name imp = list_byte_of_string "k_square" -> addr = ka))
      (List.filter (fun imp => negb (is_memory imp)) (mod_imports m))
      (firstn (List.length (function_imports m)) (inst_funcs inst)).

(* Element i of the output is a^(first + i). The exponent is an integer and
   does not wrap at 2^64. Only the 24 * count bytes at out may differ. *)
Definition powers_written (ma : memaddr) (a : E) (first count : Z) (out : I32.int)
    (s t : store_record) : Prop :=
  s_funcs t = s_funcs s /\ s_tables t = s_tables s /\ s_globals t = s_globals s /\
  s_elems t = s_elems s /\ s_datas t = s_datas s /\
  List.length (s_mems t) = List.length (s_mems s) /\
  (forall other, other <> ma -> lookup_N (s_mems t) other = lookup_N (s_mems s) other) /\
  exists before after,
    lookup_N (s_mems s) ma = Some before /\ lookup_N (s_mems t) ma = Some after /\
    meminst_type after = meminst_type before /\
    mem_length after = mem_length before /\
    (forall i, (0 <= i < count)%Z ->
      read_bytes after (Z.to_N (I32.unsigned out + 24 * i)) 24 =
      Some (encode (power a (Z.to_nat (first + i))))) /\
    forall x : N,
      (Z.of_N x < I32.unsigned out \/ I32.unsigned out + 24 * count <= Z.of_N x)%Z ->
      mem_lookup x (meminst_data after) = mem_lookup x (meminst_data before).

(* Both inputs are read from the initial memory. The result is the number
   of bytes as a nonnegative i32, so an answer of 2^31 bytes or more never
   fits. Z does not wrap, so a large count cannot pass for a small one. *)
Definition powers_outcome ma p pl q ql out n scratch k s t result :=
  let valid := powers_regions p pl q ql out n scratch k in
  (~ valid /\ result = I32.repr (-2) /\ t = s) \/
  (valid /\ exists mem xs range a,
    lookup_N (s_mems s) ma = Some mem /\
    read_bytes mem (Z.to_N (I32.unsigned p)) 24 = Some xs /\ decode xs = Some a /\
    read_bytes mem (Z.to_N (I32.unsigned q)) 16 = Some range /\
    let first := I64.unsigned (limb range 0) in
    let count := I64.unsigned (limb range 1) in
    let fits := (24 * count <= I32.unsigned n /\ 24 * count < 2^31)%Z in
    ((~ fits /\ result = I32.repr (-1) /\ t = s) \/
     (fits /\ result = I32.repr (24 * count) /\ powers_written ma a first count out s t))).

Definition powers_correct m km :=
  (exists s inst a ma, powers_linked m km s inst a ma) /\
  forall s inst a ma, powers_linked m km s inst a ma ->
  forall hs caller p pl q ql out n scratch k,
    finishes
      (fun final => exists t result,
        final = (hs, t, caller, v_to_e_list [word result]) /\
        powers_outcome ma p pl q ql out n scratch k s t result)
      (hs, s, caller,
       v_to_e_list (List.map word [p; pl; q; ql; out; n; scratch; k]) ++ [AI_invoke a]).
End Powers.

Definition powers (e_bytes k_bytes : list Byte.byte) : Prop :=
  FieldKContract.square k_bytes /\
  exists m km, run_parse_module e_bytes = Some m /\ run_parse_module k_bytes = Some km /\
    interface_for powers_signature "e_powers" m /\
    (exists ty, In (k_square_import ty) (mod_imports m) /\
                lookup_N (mod_types m) ty = Some FieldKContract.square_signature) /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory), @powers_correct hfc memory runtime m km.

Definition accepted e_bytes k_bytes :=
  codec e_bytes /\ add e_bytes k_bytes /\ mul e_bytes k_bytes /\ powers e_bytes k_bytes.
