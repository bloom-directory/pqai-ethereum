From Stdlib Require Import List NArith ZArith Lia Bool.
From Wasm Require Import bytes datatypes operations opsem.
From Specs Require FieldEContract TranscriptContract.
From PQAI Require Import FieldEMemory TranscriptSteps TranscriptMemory TranscriptCode.
From PQAI Require Import TranscriptGuards TranscriptWalk.
Import ListNotations.
Local Open Scope list_scope.
Module F := FieldEContract.
Module T := TranscriptContract.

(* The program of transcript.wat. Locals 0 to 7 are the arguments: proof
   and length, plan and length, output and length, scratch and length.
   Local 8 counts plan bytes read and 9 proof bytes unread. Local 10 is the
   width of a request, 11 the response tag, 12 the source and 13 the target
   of the next copy. *)
Definition command := Bin Add (Get 2) (Get 8).
Definition more := Bin Ne (Get 8) (Get 3).
Definition ones := Bin Eq (Get 10) (Lit (-1)).
(* One round of the first pass: subtract a width, write nothing. *)
Definition measure :=
  Seq (Read 10 command)
 (Seq (When ones (Assign 10 (Lit 24)) Skip)
 (Seq (Assign 11 (Bin Or (Get 11) (Bin Lt (Get 9) (Get 10))))
 (Seq (Assign 9 (Bin Sub (Get 9) (Get 10)))
      (Assign 8 (Bin Add (Get 8) (Lit 4)))))).
(* A leftover byte gives tag 2. A rejection forgets the proof and the plan,
   so that only its tag is written. *)
Definition settle next :=
  Do (When (Bin And (zero (Get 11)) (Bin Ne (Get 9) (Lit 0))) (Assign 11 (Lit 2)) Skip)
 (Do (When (Get 11) (Seq (Assign 1 (Lit 0)) (Assign 3 (Lit 0))) Skip) next).
(* One round of the second pass: copy a token from the front or the back. *)
Definition hand_out :=
  Seq (Read 10 command)
 (Seq (When ones
        (Seq (Assign 10 (Lit 24)) (Seq (Assign 12 (Get 0)) (Assign 0 (Bin Add (Get 0) (Lit 24)))))
        (Assign 12 (Bin Add (Get 0) (Bin Sub (Get 9) (Get 10)))))
 (Seq (Assign 9 (Bin Sub (Get 9) (Get 10)))
 (Seq (Copy (Get 13) (Get 12) (Get 10))
 (Seq (Assign 13 (Bin Add (Get 13) (Get 10)))
      (Assign 8 (Bin Add (Get 8) (Lit 4))))))).
Definition finish := Return (Bin Add (Get 1) (Lit 1)).
Definition respond :=
  Choose room
    (Do (Write (Get 4) (Get 11))
    (Do (Assign 13 (Bin Add (Get 4) (Lit 1)))
    (Do (Assign 9 (Get 1))
    (Do (Assign 8 (Lit 0))
    (Do (While more hand_out) finish)))))
    (Return (Lit (-1))).
Definition cursor_code :=
  Choose valid
    (Do (Assign 9 (Get 1)) (Do (While more measure) (settle respond)))
    (Return (Lit (-2))).

Local Abbreviation u := F.I32.unsigned.
Local Abbreviation w32 := F.I32.repr.
Local Open Scope Z_scope.

(* The invariants name locals by integers that never wrap. A pointer may
   reach exactly 2^32, but then no byte is moved there. *)
Lemma add_repr a b : F.I32.add (w32 a) (w32 b) = w32 (a + b).
Proof. apply F.I32.eqm_samerepr, F.I32.eqm_add; apply F.I32.eqm_sym, F.I32.eqm_unsigned_repr. Qed.
Lemma sub_repr a b : F.I32.sub (w32 a) (w32 b) = w32 (a - b).
Proof. apply F.I32.eqm_samerepr, F.I32.eqm_sub; apply F.I32.eqm_sym, F.I32.eqm_unsigned_repr. Qed.
Lemma add_to x b : F.I32.add x (w32 b) = w32 (u x + b).
Proof. now rewrite <- add_repr, F.I32.repr_unsigned. Qed.
Lemma addr_repr z : 0 <= z < 2^32 -> addr (w32 z) = Z.to_N z.
Proof. intro H. unfold addr. now rewrite u_repr. Qed.
Lemma u_repr_le z : 0 <= z -> u (w32 z) <= z.
Proof. intro H. rewrite F.I32.unsigned_repr_eq. now apply Z.mod_le. Qed.

(* All ones asks for a scalar. *)
Lemma ones_test z : 0 <= z < 2^32 ->
  calc Eq (w32 z) (w32 (-1)) = if Z.eqb z T.scalar then F.I32.one else F.I32.zero.
Proof.
  intro R. cbn [calc]. unfold F.I32.eq. rewrite u_repr by exact R.
  change (u (w32 (-1))) with T.scalar.
  destruct (Coqlib.zeq z T.scalar) as [-> | N]; [reflexivity|].
  destruct (Z.eqb_spec z T.scalar); [contradiction|reflexivity].
Qed.

(* The effect of one round of each loop on the locals. *)
Section Rounds.
Context {memory : BlockUpdateMemory}.
Variables (l cmds len out n r k : F.I32.int).

Lemma measure_round (K : post) p i left w tag src to (a b c d : F.B8.int) m :
  slice m (addr (w32 (u cmds + i))) [a;b;c;d] ->
  let v := w32 (width (F.join [a;b;c;d])) in
  K [p;l;cmds;len;out;n;r;k;w32 (i + 4);F.I32.sub left v;v;F.I32.or tag (calc Lt left v);src;to] m ->
  wp measure K [p;l;cmds;len;out;n;r;k;w32 i;left;w;tag;src;to] m.
Proof.
  intros B v H. cbn [measure command ones wp eval nth calc put]. change (calc Add) with F.I32.add.
  exists [a;b;c;d]. split; [reflexivity|]. rewrite add_to. split; [exact B|].
  change (wasm_bool (F.I32.eq (w32 (F.join [a;b;c;d])) (w32 (-1))))
    with (calc Eq (w32 (F.join [a;b;c;d])) (w32 (-1))).
  rewrite ones_test by apply word_range. unfold width in v. rewrite add_repr.
  destruct (Z.eqb (F.join [a;b;c;d]) T.scalar);
    (split; intro C; [try (now destruct C)|try discriminate C]); exact H.
Qed.

(* Where the token of request z starts, and the front after it. *)
Definition source z f left := if Z.eqb z T.scalar then f else f + (left - z).
Definition front z f := if Z.eqb z T.scalar then f + 24 else f.

Lemma hand_out_round (K : post) f i left w tag src to (a b c d : F.B8.int) (bs : list F.B8.int) m :
  let z := F.join [a;b;c;d] in
  slice m (addr (w32 (u cmds + i))) [a;b;c;d] ->
  Z.of_nat (List.length bs) = width z ->
  slice m (addr (w32 (source z f left))) bs ->
  (addr (w32 (source z f left)) + N.of_nat (List.length bs) <= mem_length m)%N ->
  (addr (w32 to) + N.of_nat (List.length bs) <= mem_length m)%N ->
  (forall m', stored m (addr (w32 to)) bs m' ->
    K [w32 (front z f);l;cmds;len;out;n;r;k;w32 (i + 4);w32 (left - width z);w32 (width z);
       tag;w32 (source z f left);w32 (to + width z)] m') ->
  wp hand_out K [w32 f;l;cmds;len;out;n;r;k;w32 i;w32 left;w;tag;src;w32 to] m.
Proof.
  intros z B L S Bs Bt H. cbn [hand_out command ones wp eval nth calc put].
  exists [a;b;c;d]. split; [reflexivity|]. rewrite add_to. split; [exact B|]. fold z.
  assert (W : u (w32 (width z)) = Z.of_nat (List.length bs))
    by (rewrite L; apply u_repr, width_range, word_range).
  change (wasm_bool (F.I32.eq (w32 z) (w32 (-1)))) with (calc Eq (w32 z) (w32 (-1))).
  rewrite ones_test by apply word_range. rewrite ?add_repr, ?sub_repr, ?add_repr.
  unfold source, front, width in *.
  destruct (Z.eqb z T.scalar); (split; intro C; [try (now destruct C)|try discriminate C]);
    exists bs; (split; [symmetry; exact W|]); (split; [exact S|]); (split; [exact Bs|]);
    (split; [exact Bt|]); exact H.
Qed.

Lemma rounds_over step e c (Q : post) x m :
  eval x e = F.I32.zero -> Q x m -> rounds step e (S c) Q x m.
Proof. left. now split. Qed.
Lemma rounds_again step e c (Q : post) x m :
  eval x e <> F.I32.zero -> step (rounds step e c Q) x m -> rounds step e (S c) Q x m.
Proof. right. now split. Qed.
Lemma none_left i : i = u len -> calc Ne (w32 i) len = F.I32.zero.
Proof.
  intros ->. destruct (unequal (w32 (u len)) len) as [[_ N] | [Z _]]; [|exact Z].
  destruct N. apply u_repr, u_range.
Qed.
Lemma some_left i : 0 <= i < u len -> calc Ne (w32 i) len <> F.I32.zero.
Proof.
  intro H. pose proof (u_range len). destruct (unequal (w32 i) len) as [[-> _] | [_ N]]; [discriminate|].
  destruct N. rewrite u_repr by lia. lia.
Qed.
End Rounds.

Section Passes.
Context {memory : BlockUpdateMemory}.

(* Bytes away from the output are still there while it is being written. *)
Lemma still m0 m q (done : list F.B8.int) z (bs : list F.B8.int) :
  stored m0 q done m -> slice m0 (Z.to_N z) bs ->
  0 <= z -> z + Z.of_nat (List.length bs) <= 2^32 ->
  (bs = [] \/ z + Z.of_nat (List.length bs) <= Z.of_N q \/
   Z.of_N q + Z.of_nat (List.length done) <= z) ->
  slice m (addr (w32 z)) bs.
Proof.
  intros St Sl Low High D. destruct bs as [| b bs]; [apply slice_nil|].
  destruct D as [D | D]; [discriminate|]. cbn [List.length] in *. rewrite addr_repr by lia.
  apply (stored_slice _ _ _ _ _ _ St Sl). cbn [List.length]. unfold byte. lia.
Qed.
Lemma within_memory z (bs : list F.B8.int) : 0 <= z -> z + Z.of_nat (List.length bs) <= 2^32 ->
  (addr (w32 z) + N.of_nat (List.length bs) <= 2^32)%N.
Proof.
  intros Low High. pose proof (u_repr_le z Low). pose proof (u_range (w32 z)). unfold addr. lia.
Qed.
Lemma grown m0 m m' q (done : list F.B8.int) z (bs : list F.B8.int) :
  stored m0 q done m -> z = Z.of_N q + Z.of_nat (List.length done) ->
  z + Z.of_nat (List.length bs) <= 2^32 ->
  stored m (addr (w32 z)) bs m' -> stored m0 q (done ++ bs) m'.
Proof.
  intros A E High C. apply (stored_app _ _ _ _ _ _ A).
  destruct bs as [| b bs]; [exact (stored_nil _ _ _ _ C)|]. cbn [List.length] in High.
  rewrite addr_repr in C by lia. unfold byte.
  now replace (q + N.of_nat (List.length done))%N with (Z.to_N z) by lia.
Qed.

(* One command that fits: the token it copies and what stays unread. *)
Lemma served m f (a b c d : F.B8.int) rest (unread : list F.B8.int) :
  let z := F.join [a;b;c;d] in let left := Z.of_nat (List.length unread) in
  0 <= f -> slice m (Z.to_N f) unread -> verdict (a :: b :: c :: d :: rest) left = 0 ->
  exists bs unread',
    payload (a :: b :: c :: d :: rest) unread = bs ++ payload rest unread' /\
    Z.of_nat (List.length bs) = width z /\ Z.of_nat (List.length unread') = left - width z /\
    verdict rest (left - width z) = 0 /\
    slice m (Z.to_N (source z f left)) bs /\ slice m (Z.to_N (front z f)) unread' /\
    (f <= source z f left /\ source z f left + Z.of_nat (List.length bs) <= f + left) /\
    (f <= front z f /\ front z f + Z.of_nat (List.length unread') <= f + left).
Proof.
  intros z left Low S V. cbn [verdict payload] in V |- *. fold z in V |- *.
  pose proof (word_range a b c d) as R. fold z in R.
  destruct (Z.leb_spec (width z) left) as [Fit | No]; [|discriminate]. unfold left in *.
  unfold source, front, width in *. destruct (Z.eqb z T.scalar).
  - exists (firstn 24 unread), (skipn 24 unread).
    rewrite <- (firstn_skipn 24 unread) in S. apply slice_split in S as [S1 S2].
    assert (L : List.length (firstn 24 unread) = 24%nat) by (rewrite length_firstn; lia).
    unfold byte in S2. rewrite L in S2 |- *. rewrite length_skipn.
    split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [exact V|]. split; [exact S1|].
    split; [|split; lia].
    replace (Z.to_N (f + 24)) with (Z.to_N f + N.of_nat 24)%N by lia. exact S2.
  - set (cut := (List.length unread - Z.to_nat z)%nat).
    exists (skipn cut unread), (firstn cut unread).
    rewrite <- (firstn_skipn cut unread) in S. apply slice_split in S as [S1 S2].
    assert (L : List.length (firstn cut unread) = cut) by (rewrite length_firstn; lia).
    unfold byte in S2. rewrite L in S2 |- *. rewrite length_skipn.
    split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [exact V|]. split.
    { replace (Z.to_N (f + (Z.of_nat (List.length unread) - z)))
        with (Z.to_N f + N.of_nat cut)%N by lia. exact S2. }
    split; [exact S1|]. split; lia.
Qed.

Variables (l cmds len out n r k : F.I32.int).
Hypothesis Plan_end : u cmds + u len <= 2^32.

(* What the first pass still has to decide. A raised tag stays raised, and
   nothing is claimed about the unread count from then on. *)
Definition pending t plan left := if Z.eqb t 0 then verdict plan left else 1.

Lemma first_pass m (Q : post) p src to : forall c (plan : list F.B8.int) i left w t,
  List.length plan = (4 * c)%nat -> 0 <= i -> i + Z.of_nat (List.length plan) = u len ->
  slice m (Z.to_N (u cmds + i)) plan -> t = 0 \/ t = 1 ->
  (forall i' left' w' t', t' = 0 \/ t' = 1 -> pending t' [] (u left') = pending t plan (u left) ->
    Q [p;l;cmds;len;out;n;r;k;i';left';w';w32 t';src;to] m) ->
  rounds (wp measure) more (S c) Q [p;l;cmds;len;out;n;r;k;w32 i;left;w;w32 t;src;to] m.
Proof.
  induction c as [| c IH]; intros plan i left w t L Low E B T H; pose proof (u_range len) as Rl.
  - destruct plan; [|discriminate]. cbn [List.length] in E.
    apply rounds_over; [apply (none_left len i); lia|now apply H].
  - destruct plan as [| a [| b [| c' [| d rest]]]]; cbn [List.length] in L; try lia.
    cbn [List.length] in E. pose proof (u_range cmds) as Rc.
    destruct (slice_split _ _ [a;b;c';d] rest B) as [B1 B2].
    apply rounds_again; [apply (some_left len i); lia|].
    apply measure_round with (a := a) (b := b) (c := c') (d := d); [now rewrite addr_repr by lia|].
    cbv zeta. pose proof (width_range _ (word_range a b c' d)) as Rw.
    pose proof (u_repr _ Rw) as Uw. set (v := width (F.join [a;b;c';d])) in *.
    assert (B3 : slice m (Z.to_N (u cmds + (i + 4))) rest).
    { replace (Z.to_N (u cmds + (i + 4))) with (Z.to_N (u cmds + i) + N.of_nat 4)%N by lia. exact B2. }
    assert (Step : verdict (a :: b :: c' :: d :: rest) (u left) =
      if Z.leb v (u left) then verdict rest (u left - v) else 1) by reflexivity.
    destruct (less left (w32 v)) as [[-> C] | [-> C]]; rewrite Uw in C.
    + replace (F.I32.or (w32 t) F.I32.one) with (w32 1) by (destruct T as [-> | ->]; reflexivity).
      apply (IH rest); [lia|lia|lia|exact B3|now right|].
      intros i' left' w' t' T' P. apply H; [exact T'|]. rewrite P. unfold pending. rewrite Step.
      destruct (Z.leb_spec v (u left)); [lia|]. now destruct (Z.eqb t 0).
    + replace (F.I32.or (w32 t) F.I32.zero) with (w32 t) by (destruct T as [-> | ->]; reflexivity).
      apply (IH rest); [lia|lia|lia|exact B3|exact T|].
      intros i' left' w' t' T' P. apply H; [exact T'|]. rewrite P. unfold pending. rewrite Step.
      rewrite difference by (rewrite Uw; lia). rewrite Uw.
      destruct (Z.leb_spec v (u left)); [reflexivity|lia].
Qed.

Variables (m0 : meminst) (tag : Z).
Hypothesis Whole : mem_length m0 = (2^32)%N.
Hypothesis Out_end : u out + (1 + u l) <= 2^32.

(* The answer never touches this region, or the region has no bytes. *)
Definition spared z (bs : list F.B8.int) :=
  bs = [] \/ z + Z.of_nat (List.length bs) <= u out \/ u out + (1 + u l) <= z.
Lemma spared_part f (bs : list F.B8.int) z cs : spared f bs ->
  f <= z -> z + Z.of_nat (List.length cs) <= f + Z.of_nat (List.length bs) -> spared z cs.
Proof.
  intros [-> | [D | D]] Low High; [|right; left; lia|right; right; lia].
  left. apply length_zero_iff_nil. cbn [List.length] in High. lia.
Qed.
Hypothesis Plan_spared : forall plan i, 0 <= i -> i + Z.of_nat (List.length plan) <= u len ->
  spared (u cmds + i) plan.

(* The memory holds the tag and the tokens handed out so far. The unread
   bytes and the plan are stated about the original memory m0. The answer
   spares them, so the current memory still holds the same bytes. *)
Lemma second_pass (Q : post) :
  forall c (plan : list F.B8.int) i f (unread done : list F.B8.int) w src m,
  List.length plan = (4 * c)%nat -> 0 <= i -> i + Z.of_nat (List.length plan) = u len ->
  slice m0 (Z.to_N (u cmds + i)) plan ->
  0 <= f -> f + Z.of_nat (List.length unread) <= 2^32 ->
  slice m0 (Z.to_N f) unread -> spared f unread ->
  verdict plan (Z.of_nat (List.length unread)) = 0 ->
  Z.of_nat (List.length done) + Z.of_nat (List.length unread) = u l ->
  stored m0 (addr out) (F.B8.repr tag :: done) m ->
  (forall x m', nth 1 x F.I32.zero = l ->
    stored m0 (addr out) (F.B8.repr tag :: done ++ payload plan unread) m' -> Q x m') ->
  rounds (wp hand_out) more (S c) Q
    [w32 f;l;cmds;len;out;n;r;k;w32 i;w32 (Z.of_nat (List.length unread));w;w32 tag;src;
     w32 (u out + (1 + Z.of_nat (List.length done)))] m.
Proof.
  induction c as [| c IH]; intros plan i f unread done w src m L Low E B Lf Hf Sf Df V Len St H;
    pose proof (u_range len) as Rl; pose proof (u_range out) as Ro; pose proof (addr_z out) as Ao.
  - destruct plan; [|discriminate]. cbn [List.length] in E.
    apply rounds_over; [apply (none_left len i); lia|]. apply H; [reflexivity|].
    cbn [payload]. now rewrite app_nil_r.
  - destruct plan as [| a [| b [| c' [| d rest]]]]; cbn [List.length] in L; try lia.
    cbn [List.length] in E. pose proof (u_range cmds) as Rc.
    destruct (slice_split _ _ [a;b;c';d] rest B) as [B1 B2].
    apply rounds_again; [apply (some_left len i); lia|].
    destruct (served m0 f a b c' d rest unread Lf Sf V)
      as (bs & unread' & P & Lb & Lu & V' & Sb & Su & Is & If).
    set (z := F.join [a;b;c';d]) in *. set (left := Z.of_nat (List.length unread)) in *.
    assert (Pos : 0 <= left) by apply Nat2Z.is_nonneg. pose proof St as (_ & Ml & _).
    apply hand_out_round with (a := a) (b := b) (c := c') (d := d) (bs := bs); fold z.
    + apply (still m0 m _ _ _ _ St B1); cbn [List.length]; [lia|lia|]. rewrite Ao.
      destruct (Plan_spared [a;b;c';d] i Low ltac:(cbn [List.length]; lia)) as [D | [D | D]];
        [discriminate|right; left; exact D|right; right; lia].
    + exact Lb.
    + apply (still m0 m _ _ _ _ St Sb); [lia|lia|]. cbn [List.length]. rewrite Ao.
      destruct (spared_part f unread (source z f left) bs Df (proj1 Is) (proj2 Is)) as [D | [D | D]];
        [now left|right; left; exact D|right; right; lia].
    + rewrite Ml, Whole. apply within_memory; lia.
    + rewrite Ml, Whole. apply within_memory; lia.
    + intros m' W.
      assert (G : stored m0 (addr out) (F.B8.repr tag :: done ++ bs) m').
      { change (F.B8.repr tag :: done ++ bs) with ((F.B8.repr tag :: done) ++ bs).
        refine (grown m0 m m' _ (F.B8.repr tag :: done) _ bs St _ _ W); cbn [List.length]; lia. }
      replace (left - width z) with (Z.of_nat (List.length unread')) by lia.
      replace (u out + (1 + Z.of_nat (List.length done)) + width z)
        with (u out + (1 + Z.of_nat (List.length (done ++ bs)))) by (rewrite length_app; lia).
      apply (IH rest); rewrite ?length_app; try lia.
      * replace (Z.to_N (u cmds + (i + 4))) with (Z.to_N (u cmds + i) + N.of_nat 4)%N by lia. exact B2.
      * exact Su.
      * exact (spared_part f unread _ _ Df (proj1 If) (proj2 If)).
      * now rewrite Lu.
      * exact G.
      * intros x m'' N W'. apply H; [exact N|]. now rewrite P, app_assoc.
Qed.
End Passes.

Section Reply.
Context {memory : BlockUpdateMemory}.
Variables (p cmds out n r k : F.I32.int) (m0 : meminst).
Hypothesis Whole : mem_length m0 = (2^32)%N.
Hypothesis Out_end : u out + u n <= 2^32.

(* The response has one byte more than the proof that is handed out. *)
Lemma respond_run (Q : F.I32.int -> meminst -> Prop) l len c (plan proof : list F.B8.int) v i left w src to :
  0 <= v < 2^32 -> List.length plan = (4 * c)%nat ->
  Z.of_nat (List.length plan) = u len -> Z.of_nat (List.length proof) = u l ->
  u p + u l <= 2^32 -> u cmds + u len <= 2^32 ->
  slice m0 (addr p) proof -> slice m0 (addr cmds) plan ->
  F.disjoint p l out n -> F.disjoint cmds len out n ->
  verdict plan (u l) = 0 ->
  (u l + 1 <= u n /\ u l + 1 < 2^31 -> forall m,
    stored m0 (addr out) (F.B8.repr v :: payload plan proof) m -> Q (w32 (u l + 1)) m) ->
  (~ (u l + 1 <= u n /\ u l + 1 < 2^31) -> Q (w32 (-1)) m0) ->
  wpp respond Q [p;l;cmds;len;out;n;r;k;i;left;w;w32 v;src;to] m0.
Proof.
  intros Rv L Ln Ll Ep Ec Sp Sc Dp Dc V Yes No. unfold respond.
  pose proof (u_range l) as Rl. pose proof (u_range out) as Ro. pose proof (u_range p) as Rp.
  pose proof (u_range cmds) as Rc. pose proof (addr_z out) as Ao.
  destruct (room_ok p l cmds len out n [r;k;i;left;w;w32 v;src;to]) as [[E R] | [E R]];
    cbn [wpp]; rewrite E; split; intro C;
    [|discriminate C|destruct (C eq_refl)|exact (No R)].
  clear C. destruct R as [R R']. cbn [wp eval nth put]. split; [rewrite Whole; lia|].
  intros m1 St. rewrite u_repr in St by exact Rv. change (calc Add) with F.I32.add. rewrite add_to.
  (* The locals at the loop head, in the form of the invariant. *)
  exists (S c). rewrite <- (F.I32.repr_unsigned p) at 1.
  rewrite <- (F.I32.repr_unsigned l) at 2. rewrite <- Ll at 1.
  change (u out + 1) with (u out + (1 + Z.of_nat (List.length (@nil F.B8.int)))).
  unfold F.disjoint in Dp, Dc.
  apply (second_pass l cmds len out n r k Ec m0 v Whole) with (plan := plan) (i := 0);
    try assumption; try lia.
  - intros some i' Low High. destruct some as [| x some]; [now left|right].
    cbn [List.length] in *. lia.
  - now rewrite Z.add_0_r.
  - destruct proof as [| x proof]; [now left|right]. rewrite <- Ll in *. cbn [List.length] in *. lia.
  - now rewrite Ll.
  - intros x m Nth St'. cbn [app] in St'. unfold finish. cbn [wpp eval]. rewrite Nth.
    change (calc Add) with F.I32.add. rewrite add_to. now apply Yes.
Qed.
End Reply.

Lemma settle_run {memory : BlockUpdateMemory} next (Q : F.I32.int -> meminst -> Prop)
    p l cmds len out n r k i left w t src to m :
  t = 0 \/ t = 1 -> let v := pending t [] (u left) in
  (v = 0 -> wpp next Q [p;l;cmds;len;out;n;r;k;i;left;w;w32 v;src;to] m) ->
  (v <> 0 -> wpp next Q [p;w32 0;cmds;w32 0;out;n;r;k;i;left;w;w32 v;src;to] m) ->
  wpp (settle next) Q [p;l;cmds;len;out;n;r;k;i;left;w;w32 t;src;to] m.
Proof.
  intros T v Keep Drop. unfold settle, zero. cbn [wpp wp eval nth put].
  pose proof (both _ _ _ _ (equal (w32 t) (w32 0)) (unequal left (w32 0))) as D.
  change (u (w32 0)) with 0 in D. rewrite u_repr in D by lia. unfold v, pending in *. clear v.
  cbn [verdict] in *.
  destruct D as [[-> [-> L]] | [-> N]]; (split; intro C; [try (now destruct C)|try discriminate C]).
  - change (Z.eqb 0 0) with true in *. cbv iota in *.
    destruct (Z.eqb_spec (u left) 0); [contradiction|].
    split; intro C'; [now apply Drop|discriminate C'].
  - destruct T as [-> | ->].
    + change (Z.eqb 0 0) with true in *. cbv iota in *.
      destruct (Z.eqb_spec (u left) 0); [|tauto].
      split; intro C'; [now destruct C'|now apply Keep].
    + change (Z.eqb 1 0) with false in *. cbv iota in *.
      split; intro C'; [now apply Drop|discriminate C'].
Qed.

(* The contract's outcome of one call, about the memory instead of the
   store. The three cases come in the order of the specification. *)
Definition answered {memory : BlockUpdateMemory} p l cmds len out n r k m x m' :=
  let valid := T.regions p l cmds len out n r k in
  (~ valid /\ x = w32 (-2) /\ m' = m) \/
  (valid /\ exists proof plan,
    slice m (addr p) proof /\ slice m (addr cmds) plan /\
    List.length proof = Z.to_nat (u l) /\ List.length plan = Z.to_nat (u len) /\
    let answer := T.response plan proof in
    let size := Z.of_nat (List.length answer) in
    let fits := size <= u n /\ size < 2^31 in
    ((~ fits /\ x = w32 (-1) /\ m' = m) \/ (fits /\ x = w32 size /\ stored m (addr out) answer m'))).

Lemma cursor_run {memory : BlockUpdateMemory} p l cmds len out n r k m : mem_length m = (2^32)%N ->
  wpp cursor_code (answered p l cmds len out n r k m)
    ([p;l;cmds;len;out;n;r;k] ++ repeat F.I32.zero 6) m.
Proof.
  intro Whole. cbn [app repeat]. unfold cursor_code.
  destruct (valid_ok p l cmds len out n r k (repeat F.I32.zero 6)) as [[E R] | [E R]];
    cbn [repeat] in E; cbn [wpp]; rewrite E; split; intro C;
    [|discriminate C|destruct (C eq_refl)|left; split; [exact R|now split]].
  clear C E. pose proof R as (Four & [_ Ep] & [_ Ec] & [_ Eo] & _ & _ & Dp & _ & Dc & _).
  pose proof (addr_z p) as Ap. pose proof (addr_z cmds) as Ac.
  pose proof (u_range l) as Rl. pose proof (u_range len) as Rlen. pose proof (u_range out) as Ro.
  destruct (slice_exists m (addr p) (Z.to_nat (u l)) ltac:(rewrite Whole; lia)) as (proof & Lp & Sp).
  destruct (slice_exists m (addr cmds) (Z.to_nat (u len)) ltac:(rewrite Whole; lia)) as (plan & Lc & Sc).
  unfold bytes, byte in *. set (c := Z.to_nat (u len / 4)).
  pose proof (Z.div_mod (u len) 4 ltac:(lia)) as Commands. rewrite Four in Commands.
  assert (L : List.length plan = (4 * c)%nat) by (unfold c; lia).
  (* A tag and as many token bytes as the length says are the answer. *)
  assert (Final : forall v l' tokens, T.response plan proof = F.B8.repr v :: tokens ->
    Z.of_nat (List.length tokens) = u l' ->
    (u l' + 1 <= u n /\ u l' + 1 < 2^31 ->
      forall m1, stored m (addr out) (F.B8.repr v :: tokens) m1 ->
      answered p l cmds len out n r k m (w32 (u l' + 1)) m1) /\
    (~ (u l' + 1 <= u n /\ u l' + 1 < 2^31) -> answered p l cmds len out n r k m (w32 (-1)) m)).
  { intros v l' tokens A S. assert (S' : Z.of_nat (List.length (T.response plan proof)) = u l' + 1)
      by (rewrite A; cbn [List.length]; lia).
    split; [intros Fits m1 St|intro No]; right; (split; [exact R|]); exists proof, plan;
      do 4 (split; [assumption|]); cbv zeta; rewrite S'.
    - right. split; [exact Fits|]. split; [reflexivity|]. now rewrite A.
    - left. now split. }
  cbn [wp eval nth put]. exists (S c).
  apply (first_pass l cmds len out n r k Ec m _ p F.I32.zero F.I32.zero)
    with (plan := plan) (i := 0) (t := 0); [exact L|lia|lia|now rewrite Z.add_0_r|now left|].
  intros i' left' w' t' T' P. change (pending 0 plan (u l)) with (verdict plan (u l)) in P.
  assert (Ll : Z.of_nat (List.length proof) = u l) by lia.
  pose proof (response_shape c plan proof L) as Shape. cbv zeta in Shape. rewrite Ll in Shape.
  apply settle_run; [exact T'| |]; rewrite P; intro V.
  - destruct Shape as [[_ A] | [[W | W] _]]; [|lia|lia].
    destruct (Final _ l (payload plan proof) A) as [Yes No].
    { rewrite (payload_length c plan L proof); [exact Ll|now rewrite Ll]. }
    rewrite V in *.
    apply (respond_run p cmds out n r k m Whole Eo _ l len c plan proof); try assumption; lia.
  - destruct Shape as [[W _] | [W A]]; [contradiction|].
    destruct (Final _ (w32 0) [] A eq_refl) as [Yes No].
    apply (respond_run p cmds out n r k m Whole Eo _ (w32 0) (w32 0) 0%nat [] []); try assumption;
      try reflexivity; try lia; try apply slice_nil; change (u (w32 0)) with 0; try lia; now left.
Qed.
