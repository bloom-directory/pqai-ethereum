From Stdlib Require Import List NArith ZArith Lia Bool.
From mathcomp Require ssrbool ssrnat seq.
From Wasm Require Import bytes datatypes operations opsem.
From Specs Require FieldEContract.
From PQAI Require Import Steps Determinacy Termination FieldEMemory TranscriptSteps TranscriptMemory.
Import ListNotations.
Local Open Scope list_scope.

(* Loops over i32 locals and one memory.

   A program in this small language compiles to Wasm instructions. wp and
   wpp compute a precondition from a wanted postcondition. Each loop needs
   an explicit bound on its rounds. stmt_run and prog_run prove that the
   precondition is enough: every execution of the compiled code ends, and
   it ends in the postcondition. The expressions, compile, eval and
   run_expr are adapted from field-e/FieldEGuards.v. *)
Inductive oper := And | Or | Add | Sub | Eq | Ne | Le | Lt.
Inductive expr :=
| Get (j : nat)
| Lit (n : Z)
| Bin (op : oper) (x y : expr).
Inductive stmt :=
| Skip
| Assign (j : nat) (e : expr)
| Read (j : nat) (a : expr)      (* four bytes, little-endian *)
| Write (a v : expr)             (* the low byte *)
| Copy (d a n : expr)
| Seq (x y : stmt)
| When (e : expr) (x y : stmt)
| While (e : expr) (x : stmt).
Inductive prog :=
| Return (e : expr)
| Do (x : stmt) (k : prog)
| Choose (e : expr) (x y : prog).

Definition instr op :=
  match op with
  | And => BI_binop T_i32 (Binop_i BOI_and) | Or => BI_binop T_i32 (Binop_i BOI_or)
  | Add => BI_binop T_i32 (Binop_i BOI_add) | Sub => BI_binop T_i32 (Binop_i BOI_sub)
  | Eq => BI_relop T_i32 (Relop_i ROI_eq) | Ne => BI_relop T_i32 (Relop_i ROI_ne)
  | Le => BI_relop T_i32 (Relop_i (ROI_le SX_U)) | Lt => BI_relop T_i32 (Relop_i (ROI_lt SX_U))
  end.
Fixpoint compile e :=
  match e with
  | Get j => [BI_local_get (N.of_nat j)]
  | Lit n => [BI_const_num (VAL_int32 (F.I32.repr n))]
  | Bin op x y => compile x ++ compile y ++ [instr op]
  end.

(* The body of a loop ends with a branch over the if to the loop head. *)
Fixpoint code st :=
  match st with
  | Skip => []
  | Assign j e => compile e ++ [BI_local_set (N.of_nat j)]
  | Read j a => compile a ++ [BI_load T_i32 None (Build_memarg 0%N 2%N); BI_local_set (N.of_nat j)]
  | Write a v => compile a ++ compile v ++ [BI_store T_i32 (Some Tp_i8) (Build_memarg 0%N 0%N)]
  | Copy d a n => compile d ++ compile a ++ compile n ++ [BI_memory_copy]
  | Seq x y => code x ++ code y
  | When e x y => compile e ++ [BI_if (BT_valtype None) (code x) (code y)]
  | While e x =>
      [BI_loop (BT_valtype None) (compile e ++ [BI_if (BT_valtype None) (code x ++ [BI_br 1%N]) []])]
  end.
Fixpoint body k :=
  match k with
  | Return e => compile e
  | Do x k => code x ++ body k
  | Choose e x y => compile e ++ [BI_if (BT_valtype (Some (T_num T_i32))) (body x) (body y)]
  end.

Definition env := list F.I32.int.
Definition calc op x y :=
  match op with
  | And => F.I32.and x y | Or => F.I32.or x y | Add => F.I32.add x y | Sub => F.I32.sub x y
  | Eq => wasm_bool (F.I32.eq x y) | Ne => wasm_bool (negb (F.I32.eq x y))
  | Le => wasm_bool (negb (F.I32.ltu y x)) | Lt => wasm_bool (F.I32.ltu x y)
  end.
Fixpoint eval (r : env) e :=
  match e with
  | Get j => nth j r F.I32.zero
  | Lit n => F.I32.repr n
  | Bin op x y => calc op (eval r x) (eval r y)
  end.
Fixpoint put (r : env) (j : nat) x : env :=
  match r, j with
  | [], _ => []
  | _ :: r, O => x :: r
  | y :: r, S j => y :: put r j x
  end.

(* Every local the code names exists. *)
Fixpoint expr_in n e :=
  match e with
  | Get j => Nat.ltb j n
  | Lit _ => true
  | Bin _ x y => expr_in n x && expr_in n y
  end.
Fixpoint stmt_in n st :=
  match st with
  | Skip => true
  | Assign j e | Read j e => Nat.ltb j n && expr_in n e
  | Write a v => expr_in n a && expr_in n v
  | Copy d a k => expr_in n d && expr_in n a && expr_in n k
  | Seq x y => stmt_in n x && stmt_in n y
  | When e x y => expr_in n e && stmt_in n x && stmt_in n y
  | While e x => expr_in n e && stmt_in n x
  end.
Fixpoint prog_in n k :=
  match k with
  | Return e => expr_in n e
  | Do x k => stmt_in n x && prog_in n k
  | Choose e x y => expr_in n e && prog_in n x && prog_in n y
  end.

Section Meaning.
Context {memory : BlockUpdateMemory}.
Definition post := env -> meminst -> Prop.

Fixpoint rounds (step : post -> post) e n (Q : post) : post :=
  match n with
  | O => fun _ _ => False
  | S n => fun r m =>
      (eval r e = F.I32.zero /\ Q r m) \/
      (eval r e <> F.I32.zero /\ step (rounds step e n Q) r m)
  end.

Fixpoint wp st (Q : post) : post := fun r m =>
  match st with
  | Skip => Q r m
  | Assign j e => Q (put r j (eval r e)) m
  | Read j a => exists bs, List.length bs = 4 /\ slice m (addr (eval r a)) bs /\
      Q (put r j (F.I32.repr (F.join bs))) m
  | Write a v => (addr (eval r a) < mem_length m)%N /\
      forall m', stored m (addr (eval r a)) [F.B8.repr (F.I32.unsigned (eval r v))] m' -> Q r m'
  | Copy d a n => exists bs, Z.of_nat (List.length bs) = F.I32.unsigned (eval r n) /\
      slice m (addr (eval r a)) bs /\
      (addr (eval r a) + N.of_nat (List.length bs) <= mem_length m)%N /\
      (addr (eval r d) + N.of_nat (List.length bs) <= mem_length m)%N /\
      forall m', stored m (addr (eval r d)) bs m' -> Q r m'
  | Seq x y => wp x (wp y Q) r m
  | When e x y => (eval r e <> F.I32.zero -> wp x Q r m) /\ (eval r e = F.I32.zero -> wp y Q r m)
  | While e x => exists n, rounds (wp x) e n Q r m
  end.

Fixpoint wpp k (Q : F.I32.int -> meminst -> Prop) : post := fun r m =>
  match k with
  | Return e => Q (eval r e) m
  | Do x k => wp x (wpp k Q) r m
  | Choose e x y => (eval r e <> F.I32.zero -> wpp x Q r m) /\ (eval r e = F.I32.zero -> wpp y Q r m)
  end.
End Meaning.

Lemma put_length r j x : List.length (put r j x) = List.length r.
Proof. revert j. induction r as [| y r IH]; intros [| j]; cbn; auto. Qed.

Lemma put_word r j x d : j < List.length r ->
  List.map F.word (put r j x) = seq.set_nth d (List.map F.word r) j (F.word x).
Proof.
  revert j. induction r as [| y r IH]; intros [| j] H; cbn in *; try lia; [reflexivity|].
  f_equal. apply IH. lia.
Qed.

Local Abbreviation u := F.I32.unsigned.
Lemma u_range x : (0 <= u x < 2^32)%Z.
Proof. exact (F.I32.unsigned_range x). Qed.
Lemma u_repr z : (0 <= z < 2^32)%Z -> u (F.I32.repr z) = z.
Proof. intro H. apply F.I32.unsigned_repr. change F.I32.max_unsigned with (2^32-1)%Z. lia. Qed.
Lemma addr_z x : Z.of_N (addr x) = u x.
Proof. unfold addr. pose proof (u_range x). lia. Qed.

Lemma set_nth_same {A} (xs : list A) i d x : i < List.length xs ->
  nth_error (seq.set_nth d xs i x) i = Some x.
Proof.
  revert i. induction xs as [| y xs IH]; intros [| i] H; cbn in *; try lia; [reflexivity|].
  apply IH. lia.
Qed.
Lemma set_nth_twice {A} (xs : list A) i d d' x y : i < List.length xs ->
  seq.set_nth d (seq.set_nth d' xs i x) i y = seq.set_nth d xs i y.
Proof.
  revert i. induction xs as [| z xs IH]; intros [| i] H; cbn in *; try lia; [reflexivity|].
  f_equal. apply IH. lia.
Qed.

Section Run.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.
Variables (goal : F.state -> Prop) (hs : host_state) (s : store_record) (caller : frame)
  (inst : moduleinst) (ma : memaddr).
Hypothesis Hinst : inst_mems inst = [ma].
Hypothesis Hma : N.to_nat ma < List.length (s_mems s).

(* The whole store stays s, except for the contents of the shared memory. *)
Definition with_memory m := upd_s_mem s (seq.set_nth m (s_mems s) (N.to_nat ma) m).
Definition run ls r m es :=
  F.finishes goal (inside hs (with_memory m) caller (Build_frame (List.map F.word r) inst) ls es).

Lemma with_memory_get m : smem (with_memory m) inst = Some m.
Proof.
  unfold smem. rewrite Hinst. cbn. unfold lookup_N. now apply set_nth_same.
Qed.

Lemma with_memory_store m m' a (x : i32) :
  store_packed m a 0%N (serialise_num (VAL_int32 x)) (ssrnat.nat_of_bin (tp_length Tp_i8)) = Some m' ->
  smem_store_packed (with_memory m) inst a 0%N (VAL_int32 x) Tp_i8 = Some (with_memory m').
Proof.
  intro H. unfold smem_store_packed. rewrite Hinst. change (lookup_N [ma] 0%N) with (Some ma).
  cbv beta iota. pose proof (with_memory_get m) as G. unfold smem in G. rewrite Hinst in G.
  change (lookup_N [ma] 0%N) with (Some ma) in G. cbv beta iota in G. rewrite G, H.
  unfold with_memory, upd_s_mem. cbn [s_mems s_funcs s_tables s_globals s_elems s_datas].
  f_equal. f_equal. now apply set_nth_twice.
Qed.

(* Run one reduction with values below it on the stack and code after it. *)
Lemma in_stack hs1 s1 f es hs2 s2 f2 es2 vs tail :
  reduce hs1 s1 f es hs2 s2 f2 es2 ->
  reduce hs1 s1 f (v_to_e_list vs ++ es ++ tail) hs2 s2 f2 (v_to_e_list vs ++ es2 ++ tail).
Proof.
  intro H. eapply r_label with (lh := LH_base vs tail); [exact H|reflexivity|reflexivity].
Qed.

Lemma run_get ls r m vs j tail : j < List.length r ->
  run ls r m (v_to_e_list vs ++ int (nth j r F.I32.zero) :: tail) ->
  run ls r m (v_to_e_list vs ++ AI_basic (BI_local_get (N.of_nat j)) :: tail).
Proof.
  intro H. eapply plain_step; [rewrite focus_values; reflexivity|reflexivity|].
  refine (local_get_step (hs, with_memory m) (Build_frame (List.map F.word r) inst) (N.of_nat j)
    (F.word (nth j r F.I32.zero)) vs tail _).
  cbn [f_locs]. unfold lookup_N.
  rewrite Nat2N.id, nth_error_map, (nth_error_nth' _ F.I32.zero H). reflexivity.
Qed.

Lemma run_set ls r m j x tail : j < List.length r ->
  run ls (put r j x) m tail ->
  run ls r m (int x :: AI_basic (BI_local_set (N.of_nat j)) :: tail).
Proof.
  intro H. eapply (plain_step _ _ _ _ _ _ _ [int x]); [reflexivity|reflexivity|].
  refine (local_set_step (hs, with_memory m) (Build_frame (List.map F.word r) inst)
    (Build_frame (List.map F.word (put r j x)) inst) (N.of_nat j) (F.word x) (F.word x) [] tail
    eq_refl _ _); cbn [f_locs]; rewrite Nat2N.id.
  - now rewrite length_map.
  - now apply put_word.
Qed.

Lemma run_bin ls r m vs op x y tail :
  run ls r m (v_to_e_list vs ++ int (calc op x y) :: tail) ->
  run ls r m (v_to_e_list vs ++ int x :: int y :: AI_basic (instr op) :: tail).
Proof.
  destruct op; cbn [instr];
    (eapply plain_step; [rewrite focus_values; reflexivity|reflexivity|]).
  1-4: apply (binop_i32_step (hs, with_memory m)); reflexivity.
  all: apply (relop_i32_step (hs, with_memory m)); reflexivity.
Qed.

Lemma stack_snoc vs x tail :
  v_to_e_list (vs ++ [F.word x]) ++ tail = v_to_e_list vs ++ int x :: tail.
Proof. unfold v_to_e_list. change (@seq.map) with (@List.map). rewrite map_app, <- app_assoc. reflexivity. Qed.

Lemma run_expr e : forall ls r m vs tail, expr_in (List.length r) e = true ->
  run ls r m (v_to_e_list vs ++ int (eval r e) :: tail) ->
  run ls r m (v_to_e_list vs ++ to_e_list (compile e) ++ tail).
Proof.
  induction e as [j | n | op x IHx y IHy]; intros ls r m vs tail S H; cbn [compile expr_in] in *.
  - apply run_get; [now apply Nat.ltb_lt|exact H].
  - exact H.
  - apply andb_prop in S as [Sx Sy]. unfold to_e_list in *. change (@seq.map) with (@List.map) in *.
    rewrite !map_app, <- !app_assoc.
    apply IHx; [exact Sx|]. rewrite <- stack_snoc. apply IHy; [exact Sy|]. rewrite stack_snoc.
    now apply run_bin.
Qed.

Lemma run_load ls r m a bs tail : slice m (addr a) bs -> List.length bs = 4 ->
  run ls r m (int (F.I32.repr (F.join bs)) :: tail) ->
  run ls r m (int a :: AI_basic (BI_load T_i32 None (Build_memarg 0%N 2%N)) :: tail).
Proof.
  intros B L. eapply (plain_step _ _ _ _ _ _ _ [int a]); [reflexivity|reflexivity|].
  apply (in_stack _ _ _ [int a; AI_basic (BI_load T_i32 None (Build_memarg 0%N 2%N))] _ _ _
    [int (F.I32.repr (F.join bs))] [] tail).
  unfold int. rewrite <- word_value. eapply r_load_success.
  - apply with_memory_get.
  - now apply load_word.
Qed.

Lemma run_store ls r m m' a v tail :
  store_packed m (addr a) 0%N (serialise_num (VAL_int32 v)) (ssrnat.nat_of_bin (tp_length Tp_i8)) = Some m' ->
  run ls r m' tail ->
  run ls r m (int a :: int v :: AI_basic (BI_store T_i32 (Some Tp_i8) (Build_memarg 0%N 0%N)) :: tail).
Proof.
  intros H. eapply (plain_step _ _ _ _ _ _ _ [int a; int v]); [reflexivity|reflexivity|].
  apply (in_stack _ _ _ [int a; int v; AI_basic (BI_store T_i32 (Some Tp_i8) (Build_memarg 0%N 0%N))]
    _ _ _ [] [] tail).
  apply r_store_packed_success; [|reflexivity].
  exact (with_memory_store m m' (addr a) v H).
Qed.

(* One byte of memory.copy: load it, then store it. *)
Lemma run_byte ls r m a d b tail : slice m (addr a) [b] -> (addr d < mem_length m)%N ->
  (forall m', stored m (addr d) [b] m' -> run ls r m' tail) ->
  run ls r m (int d :: int a :: AI_basic (BI_load T_i32 (Some (Tp_i8, SX_U)) (Build_memarg 0%N 0%N)) ::
    AI_basic (BI_store T_i32 (Some Tp_i8) (Build_memarg 0%N 0%N)) :: tail).
Proof.
  intros B D H. destruct (load_byte m (addr a) b B) as (bs & Load & x & X & Low).
  eapply (plain_step _ _ _ _ _ _ _ [int d; int a]); [reflexivity|reflexivity| |].
  - apply (in_stack _ _ _ [int a; AI_basic (BI_load T_i32 (Some (Tp_i8, SX_U)) (Build_memarg 0%N 0%N))]
      _ _ _ [num (wasm_deserialise bs T_i32)] [F.word d]
      (AI_basic (BI_store T_i32 (Some Tp_i8) (Build_memarg 0%N 0%N)) :: tail)).
    eapply r_load_packed_success; [apply with_memory_get|exact Load].
  - rewrite X. destruct (store_byte m (addr d) x D) as (m' & Store & W). rewrite Low in W.
    exact (run_store ls r m m' d x tail Store (H m' W)).
Qed.

Local Open Scope Z_scope.

(* Every byte moves before it can be overwritten, whichever side the
   target is on, so this holds for overlapping regions too. *)
Lemma run_copy ls r tail : forall k m d a n bs, List.length bs = k ->
  Z.of_nat k = u n -> slice m (addr a) bs ->
  u a + u n <= Z.of_N (mem_length m) -> u d + u n <= Z.of_N (mem_length m) ->
  Z.of_N (mem_length m) <= 2^32 ->
  (forall m', stored m (addr d) bs m' -> run ls r m' tail) ->
  run ls r m (int d :: int a :: int n :: AI_basic BI_memory_copy :: tail).
Proof.
  induction k as [| k IH]; intros m d a n bs L N B A D M H;
    (eapply (plain_step _ _ _ _ _ _ _ [int d; int a; int n] BI_memory_copy tail (with_memory m)
      (Build_frame (List.map F.word r) inst)
      (v_to_e_list [] ++ copy_next (Z.of_N (mem_length m)) d a n ++ tail));
    [reflexivity|reflexivity|
     apply (in_stack _ _ _ [int d; int a; int n; AI_basic BI_memory_copy] _ _ _ _ [] tail)|]).
  - rewrite copy_nothing by (unfold within; lia).
    eapply r_memory_copy_return; [apply with_memory_get|exact A|exact D|].
    change (u n = 0). lia.
  - rewrite copy_nothing by (unfold within; lia). destruct bs; [|discriminate].
    apply H. apply stored_nothing.
  - destruct (Z.le_gt_cases (u d) (u a)) as [O | O].
    + rewrite copy_front by (unfold within; lia).
      eapply r_memory_copy_forward; try reflexivity;
        [apply with_memory_get|exact A|exact D| |exact O].
      change (u n <> 0). lia.
    + rewrite copy_back by (unfold within; lia).
      eapply r_memory_copy_backward; try reflexivity;
        [apply with_memory_get|exact A|exact D| |].
      * change (u n <> 0). lia.
      * change (u d > u a). lia.
  - pose proof (u_range n) as Rn.
    assert (N1 : u (F.I32.repr (u n - 1)) = Z.of_nat k) by (rewrite u_repr; lia).
    destruct (Z.le_gt_cases (u d) (u a)) as [O | O].
    + rewrite copy_front by (unfold within; lia). destruct bs as [| b bs]; [discriminate|].
      injection L as L. destruct (slice_split _ _ [b] bs B) as [B1 B2].
      apply (run_byte ls r m a d b); [exact B1|unfold addr; pose proof (u_range d); lia|].
      intros m1 W1. pose proof W1 as (_ & Len & _).
      (* The next addresses only wrap when no byte is left. *)
      assert (Next : forall x, u x + u n <= 2^32 ->
        u (F.I32.repr (u x + 1)) <= u x + 1 /\ (k <> 0%nat -> u (F.I32.repr (u x + 1)) = u x + 1)).
      { intros x X. pose proof (u_range x). split; [|intro K; apply u_repr; lia].
        change (u (F.I32.repr (u x + 1))) with (F.I32.Z_mod_modulus (u x + 1)).
        rewrite F.I32.Z_mod_modulus_eq. apply Z.mod_le; [lia|reflexivity]. }
      destruct (Next a ltac:(lia)) as [A1 A2], (Next d ltac:(lia)) as [D1 D2].
      apply (IH m1 _ _ _ bs L (eq_sym N1)); rewrite ?N1, ?Len; try lia.
      * destruct bs as [| c bs]; [apply slice_nil|]. cbn in L.
        apply (stored_slice _ _ _ _ _ _ W1);
          (replace (addr (F.I32.repr (u a + 1))) with (addr a + 1)%N
            by (unfold addr; rewrite A2 by lia; pose proof (u_range a); lia)); [exact B2|].
        right. unfold addr. cbn. pose proof (u_range d). pose proof (u_range a). lia.
      * intros m2 W2. apply H. apply (stored_app _ _ [b] bs m1 m2 W1). destruct bs as [| c bs].
        -- exact (stored_nil _ _ _ _ W2).
        -- cbn in L. replace (addr d + N.of_nat (List.length [b]))%N with (addr (F.I32.repr (u d + 1)))
             by (unfold addr; rewrite D2 by lia; cbn; pose proof (u_range d); lia). exact W2.
    + rewrite copy_back by (unfold within; lia).
      destruct bs as [| b bs _] using rev_ind; [discriminate|].
      rewrite length_app in L. cbn in L. assert (L1 : List.length bs = k) by lia.
      destruct (slice_split _ _ bs [b] B) as [B1 B2].
      assert (Last : forall x, u x + u n <= 2^32 ->
        addr (F.I32.repr (u x + (u n - 1))) = (addr x + N.of_nat (List.length bs))%N).
      { intros x X. pose proof (u_range x). unfold addr. rewrite u_repr by lia. lia. }
      apply (run_byte ls r m _ _ b); rewrite Last by lia;
        [exact B2|unfold addr; pose proof (u_range d); lia|].
      intros m1 W1. pose proof W1 as (_ & Len & _).
      apply (IH m1 _ _ _ bs L1 (eq_sym N1)); rewrite ?N1, ?Len; try lia.
      * apply (stored_slice _ _ _ _ _ _ W1 B1). left. unfold addr.
        pose proof (u_range d). pose proof (u_range a). lia.
      * intros m2 W2. apply H. exact (stored_app_back _ _ bs [b] m1 m2 W1 W2).
Qed.
Local Close Scope Z_scope.

Definition results (t : option value_type) := match t with Some t => [t] | None => [] end.

Lemma run_if ls r m t c yes no tail :
  (c <> F.I32.zero ->
    run (Level (List.length (results t)) [] [] tail :: ls) r m (to_e_list yes)) ->
  (c = F.I32.zero ->
    run (Level (List.length (results t)) [] [] tail :: ls) r m (to_e_list no)) ->
  run ls r m (int c :: AI_basic (BI_if (BT_valtype t) yes no) :: tail).
Proof.
  intros Yes No.
  assert (Block : forall es, run (Level (List.length (results t)) [] [] tail :: ls) r m (to_e_list es) ->
    run ls r m (AI_basic (BI_block (BT_valtype t) es) :: tail)).
  { intros es H. eapply (plain_step _ _ _ _ _ _ _ []); [reflexivity|reflexivity| |exact H].
    apply (in_stack _ _ _ [AI_basic (BI_block (BT_valtype t) es)] _ _ _
      [AI_label (List.length (results t)) [] (to_e_list es)] [] tail).
    eapply r_block with (vs := []) (t1s := []) (t2s := results t); try reflexivity.
    destruct t; reflexivity. }
  destruct (F.I32.eq_dec c F.I32.zero) as [Z | N];
    (eapply (plain_step _ _ _ _ _ _ _ [int c]); [reflexivity|reflexivity| |]).
  - apply (in_stack _ _ _ [int c; AI_basic (BI_if (BT_valtype t) yes no)] _ _ _
      [AI_basic (BI_block (BT_valtype t) no)] [] tail).
    apply r_simple, rs_if_false. exact Z.
  - apply Block. now apply No.
  - apply (in_stack _ _ _ [int c; AI_basic (BI_if (BT_valtype t) yes no)] _ _ _
      [AI_basic (BI_block (BT_valtype t) yes)] [] tail).
    apply r_simple, rs_if_true. exact N.
  - apply Block. now apply Yes.
Qed.

Lemma run_loop ls r m es tail :
  run (Level 0 [AI_basic (BI_loop (BT_valtype None) es)] [] tail :: ls) r m (to_e_list es) ->
  run ls r m (AI_basic (BI_loop (BT_valtype None) es) :: tail).
Proof.
  intro H. eapply (plain_step _ _ _ _ _ _ _ []); [reflexivity|reflexivity| |exact H].
  apply (in_stack _ _ _ [AI_basic (BI_loop (BT_valtype None) es)] _ _ _
    [AI_label 0 [AI_basic (BI_loop (BT_valtype None) es)] (to_e_list es)] [] tail).
  eapply r_loop with (vs := []) (t1s := []) (t2s := []); reflexivity.
Qed.

Lemma run_leave ls r m l vs :
  run ls r m (v_to_e_list (below l) ++ v_to_e_list vs ++ beyond l) ->
  run (l :: ls) r m (v_to_e_list vs).
Proof. apply leave_label. Qed.

Lemma e_list_app xs ys : to_e_list (xs ++ ys) = to_e_list xs ++ to_e_list ys.
Proof. unfold to_e_list. change (@seq.map) with (@List.map). apply map_app. Qed.

(* The central rule. The continuation tail runs in every state that
   satisfies the postcondition Q. *)
Lemma stmt_run n st : stmt_in n st = true -> forall Q ls r m tail,
  List.length r = n -> (mem_length m <= 2^32)%N -> wp st Q r m ->
  (forall r' m', List.length r' = n -> (mem_length m' <= 2^32)%N -> Q r' m' -> run ls r' m' tail) ->
  run ls r m (to_e_list (code st) ++ tail).
Proof.
  induction st as [| j e | j a | a v | d a k | x IHx y IHy | e x IHx y IHy | e x IHx];
    intros S Q ls r m tail L M W K; cbn [stmt_in code wp] in *;
    repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end;
    rewrite ?e_list_app, <- ?app_assoc; subst n.
  - now apply K.
  - apply (run_expr e ls r m [] _); [assumption|]. apply run_set; [now apply Nat.ltb_lt|].
    apply K; [apply put_length|exact M|exact W].
  - apply (run_expr a ls r m [] _); [assumption|].
    destruct W as (bs & B & Sl & W). apply (run_load _ _ _ _ bs); [exact Sl|exact B|].
    apply run_set; [now apply Nat.ltb_lt|]. apply K; [apply put_length|exact M|exact W].
  - destruct W as [B W].
    apply (run_expr a ls r m [] _); [assumption|].
    apply (run_expr v ls r m [F.word (eval r a)] _); [assumption|].
    destruct (store_byte m (addr (eval r a)) (eval r v) B) as (m' & St & Sd).
    apply (run_store _ _ _ m' _ _ _ St).
    apply K; [reflexivity| |now apply W]. destruct Sd as (_ & E & _). now rewrite E.
  - destruct W as (bs & N & Sl & Ba & Bd & W).
    apply (run_expr d ls r m [] _); [assumption|].
    apply (run_expr a ls r m [F.word (eval r d)] _); [assumption|].
    apply (run_expr k ls r m [F.word (eval r d); F.word (eval r a)] _); [assumption|].
    pose proof (addr_z (eval r a)) as Ea. pose proof (addr_z (eval r d)) as Ed.
    apply (run_copy ls r tail (List.length bs) m _ _ _ bs eq_refl N Sl);
      [lia|lia|lia|].
    intros m' Sd. apply K; [reflexivity| |now apply W]. destruct Sd as (_ & E & _). now rewrite E.
  - apply (IHx ltac:(assumption) (wp y Q)); [reflexivity|exact M|exact W|].
    intros r' m' L' M' W'. now apply (IHy ltac:(assumption) Q).
  - apply (run_expr e ls r m [] _); [assumption|]. destruct W as [Wx Wy].
    apply run_if; intro C.
    + rewrite <- (app_nil_r (to_e_list (code x))).
      apply (IHx ltac:(assumption) Q); [reflexivity|exact M|now apply Wx|].
      intros r' m' L' M' W'. apply (run_leave _ _ _ _ []). now apply K.
    + rewrite <- (app_nil_r (to_e_list (code y))).
      apply (IHy ltac:(assumption) Q); [reflexivity|exact M|now apply Wy|].
      intros r' m' L' M' W'. apply (run_leave _ _ _ _ []). now apply K.
  - destruct W as [k W]. remember (List.length r) as n eqn:L. symmetry in L.
    set (loop := AI_basic (BI_loop (BT_valtype None)
      (compile e ++ [BI_if (BT_valtype None) (code x ++ [BI_br 1%N]) []]))).
    change (run ls r m (loop :: tail)). revert r m L M W.
    induction k as [| k IH]; intros r m L M W; [contradiction W|].
    apply run_loop. rewrite e_list_app. subst n.
    apply (run_expr e _ r m [] _); [assumption|]. apply run_if; intro C.
    + destruct W as [[Z _] | [_ W]]; [contradiction|]. rewrite e_list_app.
      apply (IHx ltac:(assumption) (rounds (wp x) e k Q)); [reflexivity|exact M|exact W|].
      intros r' m' L' M' W'. apply branch_again; [reflexivity|]. exact (IH r' m' L' M' W').
    + destruct W as [[_ W] | [N _]]; [|contradiction].
      apply (run_leave _ _ _ _ []), (run_leave _ _ _ _ []). now apply K.
Qed.

(* A program leaves one value for the label it runs in. *)
Lemma prog_run n k : prog_in n k = true -> forall Q ls r m,
  List.length r = n -> (mem_length m <= 2^32)%N -> wpp k Q r m ->
  (forall r' x m', Q x m' -> run ls r' m' [int x]) ->
  run ls r m (to_e_list (body k)).
Proof.
  induction k as [e | x k IH | e x IHx y IHy]; intros S Q ls r m L M W K; cbn [prog_in body wpp] in *;
    repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end;
    rewrite ?e_list_app; subst n.
  - rewrite <- (app_nil_r (to_e_list (compile e))).
    apply (run_expr e ls r m [] []); [assumption|]. apply (K r _ m W).
  - apply (stmt_run (List.length r) x ltac:(assumption) (wpp k Q)); [reflexivity|exact M|exact W|].
    intros r' m' L' M' W'. now apply (IH ltac:(assumption) Q).
  - apply (run_expr e ls r m [] _); [assumption|]. destruct W as [Wx Wy].
    apply run_if; intro C; [apply (IHx ltac:(assumption) Q)|apply (IHy ltac:(assumption) Q)];
      try reflexivity; try exact M; try (now apply Wx); try (now apply Wy);
      intros r' v m' HQ; apply (run_leave _ _ _ _ [F.word v]); now apply (K r' v m').
Qed.
End Run.

Section Call.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Lemma with_memory_same (s : store_record) ma m : lookup_N (s_mems s) ma = Some m ->
  with_memory s ma m = s.
Proof.
  intro H. unfold with_memory, upd_s_mem. destruct s as [fs ts ms gs es ds]. cbn in *. f_equal.
  unfold lookup_N in H. revert H. generalize (N.to_nat ma). clear.
  induction ms as [| x ms IH]; intros [| i] H; cbn in *; try discriminate.
  - now injection H as ->.
  - f_equal. now apply IH.
Qed.

(* Calling a native function whose body is a compiled program. Every
   execution returns a value and a memory that satisfy Q, with the rest of
   the store, the host state and the caller unchanged. *)
Theorem call_run (goal : F.state -> Prop) hs s caller inst ma m a index params extra k args Q :
  inst_mems inst = [ma] -> lookup_N (s_mems s) ma = Some m -> (mem_length m <= 2^32)%N ->
  lookup_N (s_funcs s) a = Some (FC_func_native (Tf params [T_num T_i32]) inst
    (Build_module_func index (repeat (T_num T_i32) extra) (body k))) ->
  List.length args = List.length params -> prog_in (List.length args + extra) k = true ->
  wpp k Q (args ++ repeat F.I32.zero extra) m ->
  (forall x m', Q x m' -> goal (hs, with_memory s ma m', caller, [int x])) ->
  F.finishes goal (hs, s, caller, v_to_e_list (List.map F.word args) ++ [AI_invoke a]).
Proof.
  intros Mi Ms M Fn A S W G.
  assert (Hma : N.to_nat ma < List.length (s_mems s)).
  { apply nth_error_Some. unfold lookup_N in Ms. now rewrite Ms. }
  eapply (native_call _ (F.step _)) with
    (args := List.map F.word args) (defaults := List.map F.word (repeat F.I32.zero extra));
    [exact Fn|now rewrite length_map| |].
  - unfold default_vals. change (@seq.map) with (@List.map). rewrite <- those_those0. clear.
    induction extra as [| n IH]; [reflexivity|]. cbn [repeat List.map those0 default_val]. now rewrite IH.
  - rewrite <- map_app. rewrite <- (with_memory_same s ma m Ms) at 1.
    change (run goal hs s caller inst ma [Level 1 [] [] []] (args ++ repeat F.I32.zero extra) m
      (to_e_list (body k))).
    apply (prog_run goal hs s caller inst ma Mi Hma _ _ S Q);
      [now rewrite length_app, repeat_length|exact M|exact W|].
    intros r' x m' H. unfold run.
    change (inside hs (with_memory s ma m') caller (Build_frame (List.map F.word r') inst)
      [Level 1 [] [] []] [int x])
      with (running hs (with_memory s ma m') caller (Build_frame (List.map F.word r') inst)
        [v_to_e (F.word x)]).
    apply (returned _ (F.step _)). intro Stop. apply F.done; [now apply G|exact Stop].
Qed.
End Call.
