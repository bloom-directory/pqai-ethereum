From Stdlib Require Import List NArith ZArith Lia Bool.
From Wasm Require Import bytes datatypes operations opsem.
From PQAI Require Import Steps Determinacy Termination.
From Specs Require FieldEContract.
Import ListNotations.
Local Open Scope list_scope.
Module F := FieldEContract.

(* Every execution of structured code, for functions with loops.

   The instructions below have at most one successor in any host. That is
   proved once, in step_unique. After that a single forward step is enough
   to continue a proof about every execution, inside any nest of labels. *)

Definition num v := AI_basic (BI_const_num v).
Definition int x := num (VAL_int32 x).
Definition addr (x : i32) : N := Z.to_N (F.I32.unsigned x).

Definition or_trap {A} (x : option A) (f : A -> list administrative_instruction) :=
  match x with Some a => f a | None => [AI_trap] end.

(* memory.copy moves one byte and copies the rest. It starts at the front
   when the target is not above the source, otherwise at the back. *)
Definition copy_next (size : Z) (d a n : i32) : list administrative_instruction :=
  let u := F.I32.unsigned in
  let byte x y := [int x; int y;
    AI_basic (BI_load T_i32 (Some (Tp_i8, SX_U)) (Build_memarg 0%N 0%N));
    AI_basic (BI_store T_i32 (Some Tp_i8) (Build_memarg 0%N 0%N))] in
  let rest x y := [int x; int y; int (F.I32.repr (u n - 1)); AI_basic BI_memory_copy] in
  if (Z.leb (u a + u n) size && Z.leb (u d + u n) size)%bool then
    if Z.eqb (u n) 0 then []
    else if Z.leb (u d) (u a)
      then byte d a ++ rest (F.I32.repr (u d + 1)) (F.I32.repr (u a + 1))
      else byte (F.I32.repr (u d + (u n - 1))) (F.I32.repr (u a + (u n - 1))) ++ rest d a
  else [AI_trap].

Lemma set_nth_default {A} (xs : list A) i v d d' :
  i < List.length xs -> seq.set_nth d xs i v = seq.set_nth d' xs i v.
Proof.
  revert i. induction xs as [| x xs IH]; intros [| i] H; cbn in *; try lia; [reflexivity |].
  f_equal. apply IH. lia.
Qed.

(* Two splits of one list with ends of equal length are the same split. *)
Lemma same_end {A} (xs ys us vs : list A) :
  List.length us = List.length vs -> xs ++ us = ys ++ vs -> xs = ys /\ us = vs.
Proof.
  intros L E. assert (N : List.length xs = List.length ys).
  { apply (f_equal (@List.length A)) in E. rewrite !length_app in E. lia. }
  revert ys N E. induction xs as [| x xs IH]; intros [| y ys] N E; try discriminate; [now split|].
  injection E as -> E. injection N as N. destruct (IH ys N E) as [-> ->]. now split.
Qed.

(* Different stack values are different instructions. *)
Lemma value_injective v w : v_to_e v = v_to_e w -> v = w.
Proof.
  intro H. apply (f_equal e_to_v_opt) in H.
  assert (E : forall x, e_to_v_opt (v_to_e x) = Some x)
    by (intros [n | n | r]; [| | destruct r]; reflexivity).
  rewrite !E in H. now injection H.
Qed.

(* One label around the running code, with what lies below and after it on
   the enclosing level. The list of levels starts at the innermost one. *)
Record level := Level
  { arity : nat; resume : list administrative_instruction;
    below : list value; beyond : list administrative_instruction }.
Fixpoint plug (ls : list level) (es : list administrative_instruction) :=
  match ls with
  | [] => es
  | l :: ls => plug ls (v_to_e_list (below l) ++ AI_label (arity l) (resume l) es :: beyond l)
  end.

Section Copying.
Variables (size : Z) (d a n : i32).
Local Abbreviation u := F.I32.unsigned.
Local Open Scope Z_scope.
Definition within := u a + u n <= size /\ u d + u n <= size.
Lemma copy_outside : ~ within -> copy_next size d a n = [AI_trap].
Proof.
  unfold within, copy_next. intro H. cbv zeta.
  destruct (Z.leb_spec (u a + u n) size), (Z.leb_spec (u d + u n) size);
    cbn [andb]; try reflexivity. exfalso; lia.
Qed.
Lemma copy_inside : within -> copy_next size d a n =
  if Z.eqb (u n) 0 then []
  else if Z.leb (u d) (u a) then
    [int d; int a; AI_basic (BI_load T_i32 (Some (Tp_i8, SX_U)) (Build_memarg 0%N 0%N));
     AI_basic (BI_store T_i32 (Some Tp_i8) (Build_memarg 0%N 0%N));
     int (F.I32.repr (u d + 1)); int (F.I32.repr (u a + 1)); int (F.I32.repr (u n - 1));
     AI_basic BI_memory_copy]
  else
    [int (F.I32.repr (u d + (u n - 1))); int (F.I32.repr (u a + (u n - 1)));
     AI_basic (BI_load T_i32 (Some (Tp_i8, SX_U)) (Build_memarg 0%N 0%N));
     AI_basic (BI_store T_i32 (Some Tp_i8) (Build_memarg 0%N 0%N));
     int d; int a; int (F.I32.repr (u n - 1)); AI_basic BI_memory_copy].
Proof.
  intros [A D]. unfold copy_next. cbv zeta.
  now rewrite (proj2 (Z.leb_le _ _) A), (proj2 (Z.leb_le _ _) D).
Qed.
Lemma copy_nothing : within -> u n = 0 -> copy_next size d a n = [].
Proof. intros H N. now rewrite (copy_inside H), N. Qed.
Lemma copy_front : within -> u n <> 0 -> u d <= u a -> copy_next size d a n =
  [int d; int a; AI_basic (BI_load T_i32 (Some (Tp_i8, SX_U)) (Build_memarg 0%N 0%N));
   AI_basic (BI_store T_i32 (Some Tp_i8) (Build_memarg 0%N 0%N));
   int (F.I32.repr (u d + 1)); int (F.I32.repr (u a + 1)); int (F.I32.repr (u n - 1));
   AI_basic BI_memory_copy].
Proof.
  intros H N O. now rewrite (copy_inside H), (proj2 (Z.eqb_neq _ _) N), (proj2 (Z.leb_le _ _) O).
Qed.
Lemma copy_back : within -> u n <> 0 -> u a < u d -> copy_next size d a n =
  [int (F.I32.repr (u d + (u n - 1))); int (F.I32.repr (u a + (u n - 1)));
   AI_basic (BI_load T_i32 (Some (Tp_i8, SX_U)) (Build_memarg 0%N 0%N));
   AI_basic (BI_store T_i32 (Some Tp_i8) (Build_memarg 0%N 0%N));
   int d; int a; int (F.I32.repr (u n - 1)); AI_basic BI_memory_copy].
Proof.
  intros H N O. now rewrite (copy_inside H), (proj2 (Z.eqb_neq _ _) N), (proj2 (Z.leb_gt _ _) O).
Qed.
End Copying.

Section Steps.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* pop and push describe just the operands and results of the redex.
   Adapted from field-e/FieldESteps.v, with locals, packed accesses,
   memory.copy, if, block and loop. *)
Definition effect (hs : host_state) (s : store_record) (f : frame) redex
    (hs' : host_state) (s' : store_record) (f' : frame)
    (pop push : list administrative_instruction) : Prop :=
  match redex with
  | AI_basic (BI_local_get j) =>
      hs' = hs /\ s' = s /\ f' = f /\ pop = [] /\
      exists v, lookup_N (f_locs f) j = Some v /\ push = [v_to_e v]
  | AI_basic (BI_local_set j) =>
      hs' = hs /\ s' = s /\ push = [] /\ f_inst f' = f_inst f /\
      exists v default, pop = [v_to_e v] /\ N.to_nat j < List.length (f_locs f) /\
        f_locs f' = seq.set_nth default (f_locs f) (N.to_nat j) v
  | AI_basic (BI_binop _ op) =>
      hs' = hs /\ s' = s /\ f' = f /\ exists x y, pop = [num x; num y] /\
        push = or_trap (app_binop op x y) (fun z => [num z])
  | AI_basic (BI_relop _ op) =>
      hs' = hs /\ s' = s /\ f' = f /\ exists x y, pop = [num x; num y] /\
        push = [int (wasm_bool (app_relop op x y))]
  | AI_basic (BI_load t packed arg) =>
      hs' = hs /\ s' = s /\ f' = f /\ exists x m, pop = [int x] /\
        smem s (f_inst f) = Some m /\
        push = or_trap match packed with
          | None => load m (addr x) (memarg_offset arg) (tnum_length t)
          | Some (tp, sx) =>
              load_packed sx m (addr x) (memarg_offset arg) (tp_length tp) (tnum_length t)
          end (fun bs => [num (wasm_deserialise bs t)])
  | AI_basic (BI_store t packed arg) =>
      hs' = hs /\ f' = f /\ exists x v, pop = [int x; num v] /\
        match match packed with
          | None => smem_store s (f_inst f) (addr x) (memarg_offset arg) v t
          | Some tp => smem_store_packed s (f_inst f) (addr x) (memarg_offset arg) v tp
          end with
        | Some t' => s' = t' /\ push = []
        | None => s' = s /\ push = [AI_trap]
        end
  | AI_basic BI_memory_copy =>
      hs' = hs /\ s' = s /\ f' = f /\ exists d a n m, pop = [int d; int a; int n] /\
        smem s (f_inst f) = Some m /\ push = copy_next (Z.of_N (mem_length m)) d a n
  | AI_basic (BI_if tb yes no) =>
      hs' = hs /\ s' = s /\ f' = f /\ exists c, pop = [int c] /\
        ((c = F.I32.zero /\ push = [AI_basic (BI_block tb no)]) \/
         (c <> F.I32.zero /\ push = [AI_basic (BI_block tb yes)]))
  | AI_basic (BI_block tb es) =>
      hs' = hs /\ s' = s /\ f' = f /\ exists ins outs,
        expand (f_inst f) tb = Some (Tf ins outs) /\ List.length pop = List.length ins /\
        push = [AI_label (List.length outs) [] (pop ++ to_e_list es)]
  | AI_basic (BI_loop tb es) =>
      hs' = hs /\ s' = s /\ f' = f /\ exists ins outs,
        expand (f_inst f) tb = Some (Tf ins outs) /\ List.length pop = List.length ins /\
        push = [AI_label (List.length ins) [AI_basic (BI_loop tb es)] (pop ++ to_e_list es)]
  | AI_basic (BI_br _) => False
  | AI_label n resume body =>
      pop = [] /\
      ((exists body', reduce hs s f body hs' s' f' body' /\ push = [AI_label n resume body']) \/
       (hs' = hs /\ s' = s /\ f' = f /\
         ((const_list body = true /\ push = body) \/ body = [AI_trap] \/
          exists k (hole : lholed k) vs, const_list vs = true /\ List.length vs = n /\
            body = lfill hole (vs ++ [AI_basic (BI_br (N.of_nat k))]) /\ push = vs ++ resume)))
  | _ => True
  end.

(* Instructions with at most one successor. *)
Definition plain i :=
  match i with
  | BI_local_get _ | BI_local_set _ | BI_binop _ _ | BI_relop _ _ | BI_load _ _ _
  | BI_store _ _ _ | BI_memory_copy | BI_if _ _ _ | BI_block _ _ | BI_loop _ _ => true
  | _ => false
  end.
Definition tracked redex :=
  match redex with
  | AI_basic (BI_br _) | AI_label _ _ _ => true
  | AI_basic i => plain i
  | _ => false
  end.

Ltac expose :=
  change (@seq.cat) with (@app) in *;
  repeat first [progress cbn [focus] | rewrite value_is_const];
  cbn [is_const e_to_v_opt focus app].

Ltac access :=
  repeat split; match goal with k : Wasm_int.Int32.T |- _ => exists k end; eexists;
  (split; [reflexivity|]);
  change (addr ?k) with (Wasm_int.N_of_uint i32m k);
  match goal with
  | M : smem _ _ = Some _, L : _ = _ |- _ => split; [exact M|]; now rewrite L
  | W : _ = _ |- _ => now rewrite W
  end.
Ltac open_copy :=
  repeat match goal with v := _ : Z |- _ => subst v end;
  change (Wasm_int.Z_of_uint i32m) with F.I32.unsigned in *;
  change (Wasm_int.int_of_Z i32m) with F.I32.repr in *; subst;
  repeat split; do 4 eexists; split; [reflexivity|]; split; [eassumption|].

Lemma invert_step hs s f es hs' s' f' es' :
  reduce hs s f es hs' s' f' es' ->
  forall b r a, focus es = Some (b, r, a) -> tracked r = true ->
  exists pre pop push, b = pre ++ pop /\ es' = pre ++ push ++ a /\
    effect hs s f r hs' s' f' pop push.
Proof.
  intro Hstep. induction Hstep.
  1: destruct H.
  all: try solve [expose; intros ? ? ? E T; injection E as <- <- <-; discriminate T].
  all: try solve [subst; rewrite focus_values; expose; intros ? ? ? E T;
    injection E as <- <- <-; discriminate T].
  all: try solve [rewrite focus_const by assumption; expose; intros ? ? ? E T;
    injection E as <- <- <-; discriminate T].
  9: { destruct (focus_base lh [AI_trap]) as (vs & tail & _ & Hfill).
       rewrite Hfill in H0. subst es. rewrite focus_values.
       intros ? ? ? E T; injection E as <- <- <-. discriminate T. }
  all: try (rewrite focus_const by assumption).
  all: try (expose; intros b r tail E _; injection E as <- <- <-;
    rewrite ?app_nil_r;
    match goal with
    | |- exists _ _ _, ?pop = _ /\ ?push = _ /\ _ =>
      exists [], pop, push; split; [reflexivity|]; split; [now rewrite app_nil_r|];
      cbn [effect]
    end).
  - repeat split. exists v1, v2. split; [reflexivity|]. now rewrite H0.
  - repeat split. exists v1, v2. split; [reflexivity|]. now rewrite H0.
  - repeat split. exists v1, v2. now split.
  - split; [reflexivity|]. right. repeat split. now left.
  - split; [reflexivity|]. right. repeat split. right. now left.
  - repeat split. exists c. split; [reflexivity|]. now left.
  - repeat split. exists c. split; [reflexivity|]. now right.
  - split; [reflexivity|]. right. repeat split. right. right. exists i, lh, vs. auto.
  - repeat split. exists t1s, t2s. split; [exact H|]. split; congruence.
  - repeat split. exists t1s, t2s. split; [exact H|]. split; congruence.
  - repeat split. exists v. now split.
  - repeat split; [exact H|]. exists v, vd. split; [reflexivity|]. split; [|exact H1].
    now apply (ssrbool.elimT ssrnat.ltP).
  1-8: access.
  - open_copy. rewrite copy_outside; [reflexivity|]. unfold within. lia.
  - open_copy. rewrite copy_nothing; [reflexivity|now split|assumption].
  - open_copy. rewrite copy_front; [reflexivity|now split|assumption|assumption].
  - open_copy. rewrite copy_back; [reflexivity|now split|assumption|lia].
  - subst les les'. destruct lh as [vs tail | j vs n cont hole tail]; cbn [lfill];
      change (@seq.cat) with (@app) in *; rewrite focus_values.
    + destruct (step_focus _ _ _ _ _ _ _ _ Hstep) as (p & r & t & Hfocus & _).
      rewrite (focus_tail _ tail _ _ _ Hfocus). intros b red a E T.
      injection E as <- <- <-.
      destruct (IHHstep _ _ _ Hfocus T) as (pre & pop & push & -> & -> & H).
      exists (v_to_e_list vs ++ pre), pop, push. now rewrite <- !app_assoc.
    + intros b r a E _. injection E as <- <- <-.
      exists (v_to_e_list vs), [], [AI_label n cont (lfill hole es')].
      split; [now rewrite app_nil_r|]. split; [reflexivity|]. split; [reflexivity|].
      left. exists (lfill hole es'). split; [|reflexivity].
      eapply r_label; [exact Hstep|reflexivity|reflexivity].
Qed.

Lemma effect_unique hs s f i pre1 pop1 push1 hs1 s1 f1 pre2 pop2 push2 hs2 s2 f2 :
  plain i = true -> pre1 ++ pop1 = pre2 ++ pop2 ->
  effect hs s f (AI_basic i) hs1 s1 f1 pop1 push1 ->
  effect hs s f (AI_basic i) hs2 s2 f2 pop2 push2 ->
  hs1 = hs2 /\ s1 = s2 /\ f1 = f2 /\ pre1 = pre2 /\ push1 = push2.
Proof.
  intros P B. destruct i; try discriminate P; cbn [effect].
  - (* binop *)
    intros (-> & -> & -> & x & y & -> & ->) (-> & -> & -> & x' & y' & -> & ->).
    apply same_end in B as [-> E]; [|reflexivity]. injection E as -> ->. auto.
  - (* relop *)
    intros (-> & -> & -> & x & y & -> & ->) (-> & -> & -> & x' & y' & -> & ->).
    apply same_end in B as [-> E]; [|reflexivity]. injection E as -> ->. auto.
  - (* local.get *)
    intros (-> & -> & -> & -> & v & V & ->) (-> & -> & -> & -> & w & W & ->).
    apply same_end in B as [-> _]; [|reflexivity]. rewrite V in W. injection W as ->. auto.
  - (* local.set *)
    destruct f1 as [locs1 inst1], f2 as [locs2 inst2]. cbn [f_inst f_locs].
    intros (-> & -> & -> & -> & v & d & -> & V & ->) (-> & -> & -> & -> & w & d' & -> & W & ->).
    apply same_end in B as [-> E]; [|reflexivity]. injection E as E.
    apply value_injective in E as ->. now rewrite (set_nth_default _ _ w d d' V).
  - (* load *)
    intros (-> & -> & -> & x & m1 & -> & M & ->) (-> & -> & -> & x' & m2 & -> & M' & ->).
    apply same_end in B as [-> E]; [|reflexivity]. injection E as ->.
    rewrite M in M'. injection M' as ->. auto.
  - (* store *)
    intros (-> & -> & x & v & -> & S) (-> & -> & x' & v' & -> & S').
    apply same_end in B as [-> E]; [|reflexivity]. injection E as -> ->.
    match type of S with match ?t with _ => _ end => destruct t end;
      destruct S as [-> ->], S' as [-> ->]; auto.
  - (* memory.copy *)
    intros (-> & -> & -> & d & a & n & m1 & -> & M & ->) (-> & -> & -> & d' & a' & n' & m2 & -> & M' & ->).
    apply same_end in B as [-> E]; [|reflexivity]. injection E as -> -> ->.
    rewrite M in M'. injection M' as ->. auto.
  - (* block *)
    intros (-> & -> & -> & t1 & t2 & T & L & ->) (-> & -> & -> & t1' & t2' & T' & L' & ->).
    rewrite T in T'. injection T' as <- <-.
    apply same_end in B as [-> ->]; [auto|congruence].
  - (* loop *)
    intros (-> & -> & -> & t1 & t2 & T & L & ->) (-> & -> & -> & t1' & t2' & T' & L' & ->).
    rewrite T in T'. injection T' as <- <-.
    apply same_end in B as [-> ->]; [auto|congruence].
  - (* if *)
    intros (-> & -> & -> & c & -> & C) (-> & -> & -> & c' & -> & C').
    apply same_end in B as [-> E]; [|reflexivity]. injection E as ->.
    destruct C as [[Z ->]|[Z ->]], C' as [[Z' ->]|[Z' ->]]; try contradiction; auto.
Qed.

(* Two steps from the same place agree, whatever host runs them. *)
Lemma step_unique hs s f es b i a :
  focus es = Some (b, AI_basic i, a) -> plain i = true ->
  forall t t', reduce_tuple (hs, s, f, es) t -> reduce_tuple (hs, s, f, es) t' -> t = t'.
Proof.
  intros Hf P [[[hs1 s1] f1] es1] [[[hs2 s2] f2] es2] H1 H2.
  assert (T : tracked (AI_basic i) = true) by (destruct i; first [discriminate P|reflexivity]).
  destruct (invert_step _ _ _ _ _ _ _ _ H1 _ _ _ Hf T) as (pre1 & pop1 & push1 & B1 & -> & E1).
  destruct (invert_step _ _ _ _ _ _ _ _ H2 _ _ _ Hf T) as (pre2 & pop2 & push2 & B2 & -> & E2).
  destruct (effect_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P (eq_trans (eq_sym B1) B2) E1 E2)
    as (-> & -> & -> & -> & ->). reflexivity.
Qed.

(* The instruction in focus inside the innermost label, and the number of
   labels around it. A label whose body is only values is itself in focus. *)
Inductive innermost : list administrative_instruction -> nat -> administrative_instruction -> Prop :=
| here es b r a : focus es = Some (b, r, a) ->
    (forall n c body, r = AI_label n c body -> const_list body = true) -> innermost es 0 r
| under es b n c body a d r : focus es = Some (b, AI_label n c body, a) ->
    innermost body d r -> innermost es (S d) r.

Lemma const_focus es : const_list es = true -> focus es = None.
Proof.
  intro H. pose proof (focus_const es [] H) as F. rewrite app_nil_r in F. exact F.
Qed.

Lemma innermost_open es d r : innermost es d r -> const_list es = false.
Proof.
  destruct 1 as [es b r a H _ | es b n c body a d r H _];
    (destruct (const_list es) eqn:C; [|reflexivity]);
    rewrite (const_focus _ C) in H; discriminate.
Qed.

Lemma innermost_unique es d r : innermost es d r ->
  forall d' r', innermost es d' r' -> d = d' /\ r = r'.
Proof.
  induction 1 as [es b r a H N | es b n c body a d r H I IH]; intros d' r' J;
    destruct J as [es b' r' a' H' N' | es b' n' c' body' a' d' r' H' J];
    rewrite H in H'.
  - injection H' as _ <- _. now split.
  - injection H' as _ -> _. exfalso.
    apply innermost_open in J. rewrite (N _ _ _ eq_refl) in J. discriminate.
  - injection H' as _ <- _. exfalso.
    apply innermost_open in I. rewrite (N' _ _ _ eq_refl) in I. discriminate.
  - injection H' as _ _ _ <- _. destruct (IH _ _ J) as [-> ->]. now split.
Qed.

Lemma innermost_label vs n c es tail d r :
  innermost es d r -> innermost (v_to_e_list vs ++ AI_label n c es :: tail) (S d) r.
Proof.
  intro H. eapply under; [|exact H]. rewrite focus_values. reflexivity.
Qed.

Lemma innermost_fill k (hole : lholed k) vs r :
  const_list vs = true -> is_const r = false -> (forall n c body, r <> AI_label n c body) ->
  innermost (lfill hole (vs ++ [r])) k r.
Proof.
  intros V R N. induction hole as [ws tail | k ws n c hole IH tail]; cbn [lfill];
    change (@seq.cat) with (@app).
  - eapply here; [|intros n c body ->; now contradiction (N n c body)].
    rewrite focus_values, (focus_tail _ tail vs r []); [reflexivity|].
    rewrite focus_const by exact V. cbn. now rewrite R, app_nil_r.
  - now apply innermost_label.
Qed.

(* The next instruction does not leave es. It is no trap and no return, and
   a branch only counts when its label lies inside es. *)
Definition stays d redex :=
  match redex with
  | AI_trap | AI_basic BI_return | AI_return_invoke _ => False
  | AI_basic (BI_br l) => (l < N.of_nat d)%N
  | _ => True
  end.
Definition contained es := exists d r, innermost es d r /\ stays d r.

Lemma contained_label vs n c es tail :
  contained es -> contained (v_to_e_list vs ++ AI_label n c es :: tail).
Proof.
  intros (d & r & I & K). exists (S d), r. split; [now apply innermost_label|].
  destruct r as [i | | | | | | |]; try exact K. destruct i; try exact K. cbn in *. lia.
Qed.

Lemma contained_plug ls es : contained es -> contained (plug ls es).
Proof.
  revert es. induction ls as [| l ls IH]; intros es H; [exact H|]. cbn [plug].
  apply IH. now apply contained_label.
Qed.

Lemma contained_not_jump es k (hole : lholed k) vs jump :
  contained es -> const_list vs = true ->
  jump = AI_basic (BI_br (N.of_nat k)) \/ jump = AI_basic BI_return \/
    (exists a, jump = AI_return_invoke a) ->
  es <> lfill hole (vs ++ [jump]).
Proof.
  intros (d & r & I & K) V J ->.
  assert (C : is_const jump = false) by (destruct J as [-> | [-> | [a ->]]]; reflexivity).
  assert (N : forall n c body, jump <> AI_label n c body)
    by (destruct J as [-> | [-> | [a ->]]]; discriminate).
  destruct (innermost_unique _ _ _ I _ _ (innermost_fill k hole vs jump V C N)) as [-> ->].
  destruct J as [-> | [-> | [a ->]]]; cbn in K; [lia|exact K|exact K].
Qed.

Lemma contained_not_trap es : contained es -> es <> [AI_trap].
Proof.
  intros (d & r & I & K) ->.
  assert (H : innermost [AI_trap] 0 AI_trap) by (eapply here; [reflexivity|discriminate]).
  destruct (innermost_unique _ _ _ I _ _ H) as [-> ->]. exact K.
Qed.

Lemma contained_open es : contained es -> const_list es = false.
Proof. intros (d & r & I & _). now apply innermost_open in I. Qed.

(* If es has only one possible step, so has the label around it. *)
Lemma label_unique hs s f vs n c es tail hs1 s1 f1 es1 :
  contained es ->
  (forall t, reduce_tuple (hs, s, f, es) t -> t = (hs1, s1, f1, es1)) ->
  forall t, reduce_tuple (hs, s, f, v_to_e_list vs ++ AI_label n c es :: tail) t ->
  t = (hs1, s1, f1, v_to_e_list vs ++ AI_label n c es1 :: tail).
Proof.
  intros C U [[[hs2 s2] f2] es2] H.
  assert (Hf : focus (v_to_e_list vs ++ AI_label n c es :: tail) =
    Some (v_to_e_list vs, AI_label n c es, tail))
    by (rewrite focus_values; cbn; now rewrite app_nil_r).
  destruct (invert_step _ _ _ _ _ _ _ _ H _ _ _ Hf eq_refl)
    as (pre & pop & push & B & -> & -> & [(body & Hb & ->) | (_ & _ & _ & J)]).
  - rewrite app_nil_r in B. subst pre.
    specialize (U (hs2, s2, f2, body) Hb). now injection U as -> -> -> ->.
  - exfalso. destruct J as [[J _] | [J | (k & hole & ws & V & _ & J & _)]].
    + rewrite (contained_open _ C) in J. discriminate.
    + exact (contained_not_trap _ C J).
    + exact (contained_not_jump _ k hole ws _ C V (or_introl eq_refl) J).
Qed.

Lemma plug_unique ls : forall hs s f es hs1 s1 f1 es1,
  contained es ->
  (forall t, reduce_tuple (hs, s, f, es) t -> t = (hs1, s1, f1, es1)) ->
  forall t, reduce_tuple (hs, s, f, plug ls es) t -> t = (hs1, s1, f1, plug ls es1).
Proof.
  induction ls as [| l ls IH]; intros hs s f es hs1 s1 f1 es1 C U; [exact U|]. cbn [plug].
  apply IH; [now apply contained_label|]. now apply label_unique.
Qed.

Lemma plug_step ls : forall hs s f es hs1 s1 f1 es1,
  reduce hs s f es hs1 s1 f1 es1 -> reduce hs s f (plug ls es) hs1 s1 f1 (plug ls es1).
Proof.
  induction ls as [| l ls IH]; intros hs s f es hs1 s1 f1 es1 H; [exact H|]. cbn [plug].
  apply IH. eapply r_label with
    (lh := LH_rec (below l) (arity l) (resume l) (LH_base [] []) (beyond l)); [exact H| |];
    cbn [lfill v_to_e_list List.map]; change (@seq.cat) with (@app); now rewrite app_nil_r.
Qed.

(* A running call of a function with one result. *)
Definition inside hs s (caller : frame) inner ls es : F.state :=
  (hs, s, caller, [AI_frame 1 inner (plug ls es)]).

Lemma inside_step goal hs s caller inner ls es hs1 s1 inner1 es1 :
  contained es -> reduce hs s inner es hs1 s1 inner1 es1 ->
  (forall t, reduce_tuple (hs, s, inner, es) t -> t = (hs1, s1, inner1, es1)) ->
  F.finishes goal (inside hs1 s1 caller inner1 ls es1) ->
  F.finishes goal (inside hs s caller inner ls es).
Proof.
  intros C H U. apply (forced _ (F.step _)).
  - apply r_frame. now apply plug_step.
  - intros [[[hs2 s2] f2] es2] Hframe.
    destruct (step_focus _ _ _ _ _ _ _ _ Hframe) as (b & r & a & Hf & Hallowed).
    cbn in Hf. injection Hf as <- <- <-. cbn [Determinacy.allowed app] in Hallowed.
    pose proof (contained_plug ls es C) as P.
    destruct Hallowed as [(-> & inner2 & body & Hb & ->) | (_ & _ & _ & [[J _] | [J | J]])].
    + pose proof (plug_unique ls _ _ _ _ _ _ _ _ C U (hs2, s2, inner2, body) Hb) as E.
      now injection E as -> -> -> ->.
    + exfalso. rewrite (contained_open _ P) in J. discriminate.
    + exfalso. exact (contained_not_trap _ P J).
    + exfalso. destruct J as (k & hole & vs & jump & V & [J | J] & E);
        refine (contained_not_jump _ k hole vs jump P V _ E); auto.
Qed.

(* The rule used from here on. One forward step at a plain instruction
   continues a proof about every execution. *)
Lemma plain_step goal hs s caller inner ls es b i a s1 inner1 es1 :
  focus es = Some (b, AI_basic i, a) -> plain i = true ->
  reduce hs s inner es hs s1 inner1 es1 ->
  F.finishes goal (inside hs s1 caller inner1 ls es1) ->
  F.finishes goal (inside hs s caller inner ls es).
Proof.
  intros Hf P H. apply inside_step.
  - exists 0, (AI_basic i). split; [now apply (here _ _ _ _ Hf)|].
    destruct i; first [exact I|discriminate P].
  - exact H.
  - intros t Ht. exact (step_unique hs s inner es b i a Hf P t (hs, s1, inner1, es1) Ht H).
Qed.

(* A label whose body is only values passes them to the enclosing level. *)
Lemma leave_label goal hs s caller inner ls l vs :
  F.finishes goal (inside hs s caller inner ls (v_to_e_list (below l) ++ v_to_e_list vs ++ beyond l)) ->
  F.finishes goal (inside hs s caller inner (l :: ls) (v_to_e_list vs)).
Proof.
  set (es := v_to_e_list (below l) ++ AI_label (arity l) (resume l) (v_to_e_list vs) :: beyond l).
  change (inside hs s caller inner (l :: ls) (v_to_e_list vs)) with (inside hs s caller inner ls es).
  assert (Hf : focus es =
    Some (v_to_e_list (below l), AI_label (arity l) (resume l) (v_to_e_list vs), beyond l))
    by (unfold es; rewrite focus_values; cbn; now rewrite app_nil_r).
  apply inside_step.
  - exists 0, (AI_label (arity l) (resume l) (v_to_e_list vs)). split; [|exact I].
    eapply here; [exact Hf|]. intros n c body E. injection E as _ _ <-. apply const_list_values.
  - eapply r_label with (lh := LH_base (below l) (beyond l)).
    + apply r_simple, rs_label_const. apply const_list_values.
    + reflexivity.
    + reflexivity.
  - intros [[[hs2 s2] f2] es2] H.
    destruct (invert_step _ _ _ _ _ _ _ _ H _ _ _ Hf eq_refl)
      as (pre & pop & push & B & -> & -> & [(body & Hb & _) | (-> & -> & -> & J)]).
    + exfalso. exact (values_stop hs s inner vs (hs2, s2, f2, body) Hb).
    + rewrite app_nil_r in B. subst pre.
      destruct J as [[_ ->] | [J | (k & hole & ws & V & _ & J & _)]]; [reflexivity| |]; exfalso.
      * pose proof (const_list_values vs) as C. rewrite J in C. discriminate.
      * assert (I0 : innermost (lfill hole (ws ++ [AI_basic (BI_br (N.of_nat k))])) k
          (AI_basic (BI_br (N.of_nat k)))) by (now apply innermost_fill).
        rewrite <- J in I0. apply innermost_open in I0. rewrite const_list_values in I0. discriminate.
Qed.

(* A branch out of es cannot run inside es. The label it names must take it. *)
Lemma escape hs s f es d l : innermost es d (AI_basic (BI_br l)) -> (N.of_nat d <= l)%N ->
  forall t, ~ reduce_tuple (hs, s, f, es) t.
Proof.
  intro H. remember (AI_basic (BI_br l)) as r eqn:R. revert hs s f.
  induction H as [es b r a Hf N | es b n c body a d r Hf I0 IH]; intros hs s f L [[[hs2 s2] f2] es2] H;
    subst r.
  - destruct (invert_step _ _ _ _ _ _ _ _ H _ _ _ Hf eq_refl) as (? & ? & ? & _ & _ & E). exact E.
  - destruct (invert_step _ _ _ _ _ _ _ _ H _ _ _ Hf eq_refl)
      as (pre & pop & push & _ & _ & _ & [(body2 & Hb & _) | (_ & _ & _ & J)]).
    + refine (IH eq_refl hs s f _ (hs2, s2, f2, body2) Hb). lia.
    + destruct J as [[J _] | [J | (k & hole & ws & V & _ & J & _)]].
      * apply innermost_open in I0. congruence.
      * subst body. assert (I1 : innermost [AI_trap] 0 AI_trap) by (eapply here; [reflexivity|discriminate]).
        destruct (innermost_unique _ _ _ I0 _ _ I1) as [_ E]. discriminate.
      * subst body.
        assert (I1 : innermost (lfill hole (ws ++ [AI_basic (BI_br (N.of_nat k))])) k
          (AI_basic (BI_br (N.of_nat k)))) by (now apply innermost_fill).
        destruct (innermost_unique _ _ _ I0 _ _ I1) as [-> E]. injection E as ->. lia.
Qed.

(* br 1 from the body of an if back to the loop around it. *)
Lemma branch_again goal hs s caller inner ls l0 l1 tail :
  arity l1 = 0 ->
  F.finishes goal (inside hs s caller inner ls (v_to_e_list (below l1) ++ resume l1 ++ beyond l1)) ->
  F.finishes goal (inside hs s caller inner (l0 :: l1 :: ls) (AI_basic (BI_br 1%N) :: tail)).
Proof.
  intro A.
  set (body := v_to_e_list (below l0) ++
    AI_label (arity l0) (resume l0) (AI_basic (BI_br 1%N) :: tail) :: beyond l0).
  set (es := v_to_e_list (below l1) ++ AI_label (arity l1) (resume l1) body :: beyond l1).
  change (inside hs s caller inner (l0 :: l1 :: ls) (AI_basic (BI_br 1%N) :: tail))
    with (inside hs s caller inner ls es).
  assert (I0 : innermost (AI_basic (BI_br 1%N) :: tail) 0 (AI_basic (BI_br 1%N)))
    by (eapply here; [reflexivity|discriminate]).
  assert (I1 : innermost body 1 (AI_basic (BI_br 1%N))) by (now apply innermost_label).
  assert (I2 : innermost es 2 (AI_basic (BI_br 1%N))) by (now apply innermost_label).
  assert (Hf : focus es = Some (v_to_e_list (below l1), AI_label (arity l1) (resume l1) body, beyond l1))
    by (unfold es; rewrite focus_values; cbn; now rewrite app_nil_r).
  apply inside_step.
  - exists 2, (AI_basic (BI_br 1%N)). split; [exact I2|]. cbn. lia.
  - eapply r_label with (lh := LH_base (below l1) (beyond l1))
      (es := [AI_label (arity l1) (resume l1) body]) (es' := resume l1).
    + apply r_simple. rewrite A.
      apply (rs_br (n := 0) (vs := []) (i := 1) (resume l1)
        (lh := LH_rec (below l0) (arity l0) (resume l0) (LH_base [] tail) (beyond l0)));
        reflexivity.
    + reflexivity.
    + reflexivity.
  - intros [[[hs2 s2] f2] es2] H.
    destruct (invert_step _ _ _ _ _ _ _ _ H _ _ _ Hf eq_refl)
      as (pre & pop & push & B & -> & -> & [(body2 & Hb & _) | (-> & -> & -> & J)]).
    + exfalso. exact (escape _ _ _ _ _ _ I1 (N.le_refl 1) (hs2, s2, f2, body2) Hb).
    + rewrite app_nil_r in B. subst pre.
      destruct J as [[J _] | [J | (k & hole & ws & V & L & J & ->)]].
      * exfalso. apply innermost_open in I1. congruence.
      * exfalso. rewrite J in I1.
        assert (I3 : innermost [AI_trap] 0 AI_trap) by (eapply here; [reflexivity|discriminate]).
        destruct (innermost_unique _ _ _ I1 _ _ I3) as [_ E]. discriminate.
      * rewrite A in L. destruct ws; [reflexivity|discriminate].
Qed.

End Steps.
