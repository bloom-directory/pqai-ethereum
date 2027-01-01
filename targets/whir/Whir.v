From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From PQAI Require Import Steps Determinacy Termination ArtifactBytes.
From Specs Require ProtocolContract WhirContract.
From PQAI Require Import ProtocolSteps ProtocolGuards ProtocolMemory.
From PQAI Require Protocol WhirSteps.
Import ListNotations.
Local Open Scope list_scope.

Module P := ProtocolContract.
Module W := WhirContract.
Module I32 := P.I32.
Module B8 := P.B8.
Local Abbreviation word := P.word.
Local Abbreviation finishes := P.finishes.
Local Abbreviation step := P.step.
Local Abbreviation done := P.done.

Definition whir_valid :=
  let p := Get 0%N in let m := Get 1%N in
  let q := Get 2%N in let n := Get 3%N in
  let r := Get 4%N in let k := Get 5%N in
  let v := Bin Eq m (Lit 16) in
  let v := Bin Band v (fits p m) in
  let v := Bin Band v (fits q n) in
  let v := Bin Band v (fits r k) in
  let v := Bin Band v (apart p m q n) in
  let v := Bin Band v (apart p m r k) in
  Bin Band v (apart q n r k).

Definition whir_short := Bin Lt (Get 3%N) (Lit 19).

Lemma whir_valid_ok p m q n r k :
  decides (eval [p;m;q;n;r;k] whir_valid) (W.regions p m q n r k).
Proof.
  set (args := [p;m;q;n;r;k]).
  pose proof (both _ _ _ _ (both _ _ _ _ (both _ _ _ _
    (both _ _ _ _ (both _ _ _ _ (both _ _ _ _ (equal m (I32.repr 16))
      (fits_ok args (Get 0%N) (Get 1%N))) (fits_ok args (Get 2%N) (Get 3%N)))
      (fits_ok args (Get 4%N) (Get 5%N)))
      (apart_ok args (Get 0%N) (Get 1%N) (Get 2%N) (Get 3%N)))
      (apart_ok args (Get 0%N) (Get 1%N) (Get 4%N) (Get 5%N)))
      (apart_ok args (Get 2%N) (Get 3%N) (Get 4%N) (Get 5%N))) as H.
  change (I32.unsigned (I32.repr 16)) with 16%Z in H.
  unfold decides, W.regions. unfold decides in H.
  destruct H as [[E T]|[E T]]; [left|right]; split; try exact E;
    unfold args in T; cbn [eval nth N.to_nat Pos.to_nat] in T; tauto.
Qed.

Definition entries : list (Z * Z * list Z) :=
  flat_map (fun r => List.map (fun n => (n, r, W.report (W.derive_config n r))) W.stack_logs)
    W.rate_logs.

Fixpoint write_bytes_from (off : nat) (bs : list Z) : list basic_instruction :=
  match bs with
  | [] => []
  | b :: rest =>
      BI_local_get 2%N ::
      BI_const_num (VAL_int32 (I32.repr b)) ::
      Protocol.store8 off ::
      write_bytes_from (S off) rest
  end.

Definition eq64 := BI_relop T_i64 (Relop_i ROI_eq).

Definition entry_code (e : Z * Z * list Z) : list basic_instruction :=
  let '(n, r, resp) := e in
  [BI_local_get 0%N; Protocol.read64 0%N; Protocol.c64 n; eq64;
   BI_local_get 0%N; Protocol.read64 8%N; Protocol.c64 r; eq64; Protocol.and32;
   BI_if (BT_valtype None)
     (write_bytes_from 0 resp ++
      [BI_const_num (VAL_int32 (I32.repr (Z.of_nat (List.length resp)))); BI_br 1%N])
     []].

Definition reject_code : list basic_instruction :=
  [BI_local_get 2%N; BI_const_num (VAL_int32 (I32.repr 1)); Protocol.store8 0;
   BI_const_num (VAL_int32 (I32.repr 1))].

Definition whir_body :=
  Protocol.guard (-2) (zero whir_valid) ++
  Protocol.guard (-1) whir_short ++
  flat_map entry_code entries ++
  reject_code.

Definition whir_function := Build_module_func 0%N [] whir_body.

Definition whir_module :=
  Build_module [P.signature] [whir_function] [] [] [] [] [] None
    [P.memory_import; W.parameters_import 0%N]
    [Build_module_export (list_byte_of_string "whir_config") (MED_func 1%N)].

Lemma module_parses : run_parse_module whir_bytes = Some whir_module.
Proof. vm_compute. reflexivity. Qed.

(* Properties of the 60 tabulated entries. *)
Definition entry_ok (e : Z * Z * list Z) : Prop :=
  let '(n, r, resp) := e in
  (0 <= n < 2^64)%Z /\ (0 <= r < 2^64)%Z /\
  resp = W.report (W.derive_config n r) /\
  List.length resp <= 19 /\
  Forall (fun b => (0 <= b < 256)%Z) resp.

Lemma entry_ok_check :
  forallb (fun '(n, r, resp) =>
    (Z.leb 0 n && Z.ltb n (2^64) && Z.leb 0 r && Z.ltb r (2^64) &&
     Nat.leb (List.length resp) 19 &&
     forallb (fun b => Z.leb 0 b && Z.ltb b 256) resp)%bool) entries = true.
Proof. vm_compute. reflexivity. Qed.

Lemma entries_ok : Forall entry_ok entries.
Proof.
  pose proof entry_ok_check as Hc.
  rewrite forallb_forall in Hc.
  apply Forall_forall. intros [[n r] resp] Hin.
  assert (Heq : resp = W.report (W.derive_config n r)).
  { unfold entries in Hin. rewrite in_flat_map in Hin.
    destruct Hin as (r' & _ & Hin'). rewrite in_map_iff in Hin'.
    destruct Hin' as (n' & E & _). injection E as <- <- <-. reflexivity. }
  specialize (Hc _ Hin).
  repeat (apply andb_prop in Hc; destruct Hc as [Hc ?]).
  repeat split; try assumption.
  - apply Z.leb_le; assumption.
  - apply Z.ltb_lt; assumption.
  - apply Z.leb_le; assumption.
  - apply Z.ltb_lt; assumption.
  - apply Nat.leb_le; assumption.
  - apply Forall_forall. intros b Hb.
    rewrite forallb_forall in H. specialize (H b Hb).
    apply andb_prop in H as [Hb1 Hb2].
    split; [apply Z.leb_le | apply Z.ltb_lt]; assumption.
Qed.

Lemma not_in_entries_whir_shape (log_n log_inv_rate : Z) :
  (forall n r resp, In (n, r, resp) entries -> ~ (log_n = n /\ log_inv_rate = r)) ->
  W.derive_config log_n log_inv_rate = W.WhirShape.
Proof.
  intro Hnot. unfold W.derive_config, W.whir_queries, W.entry.
  destruct (Z.leb_spec W.min_log_inv_rate log_inv_rate); [| reflexivity].
  change (Z.of_nat (List.length W.query_table)) with 4%Z.
  destruct (Z.ltb_spec (log_inv_rate - W.min_log_inv_rate) 4); [| reflexivity].
  cbn [andb]. unfold W.min_log_inv_rate in *.
  assert (Hr : In log_inv_rate W.rate_logs).
  { unfold W.rate_logs.
    assert (log_inv_rate = 1 \/ log_inv_rate = 2 \/ log_inv_rate = 3 \/ log_inv_rate = 4)%Z by lia.
    intuition subst; simpl; auto. }
  destruct (nth_error W.query_table (Z.to_nat (log_inv_rate - 1))) as [row|] eqn:Erow; [| reflexivity].
  assert (Hrowlen : List.length row = 15).
  { assert (Hdims : List.map (@List.length (list Z)) W.query_table = [15;15;15;15])
      by exact W.table_dimensions.
    pose proof (nth_error_map (@List.length (list Z)) (Z.to_nat (log_inv_rate - 1)) W.query_table) as Hm.
    rewrite Erow, Hdims in Hm. cbn [option_map] in Hm.
    assert (Hidx : Z.to_nat (log_inv_rate - 1) = 0 \/ Z.to_nat (log_inv_rate - 1) = 1 \/
                   Z.to_nat (log_inv_rate - 1) = 2 \/ Z.to_nat (log_inv_rate - 1) = 3) by lia.
    destruct Hidx as [Hidx | [Hidx | [Hidx | Hidx]]]; rewrite Hidx in Hm; cbn in Hm; congruence. }
  rewrite Hrowlen. change (Z.of_nat 15) with 15%Z.
  destruct (Z.leb_spec W.min_stacked_log log_n); [| reflexivity].
  destruct (Z.ltb_spec (log_n - W.min_stacked_log) 15); [| reflexivity].
  unfold W.min_stacked_log in *.
  assert (Hn : In log_n W.stack_logs).
  { unfold W.stack_logs. apply in_map_iff.
    exists (Z.to_nat log_n). split; [lia |]. apply in_seq. lia. }
  exfalso. apply (Hnot log_n log_inv_rate (W.report (W.derive_config log_n log_inv_rate))).
  - unfold entries. apply in_flat_map. exists log_inv_rate. split; [exact Hr |].
    apply in_map_iff. exists log_n. split; [reflexivity | exact Hn].
  - split; reflexivity.
Qed.

Lemma read_input_word {memory : BlockUpdateMemory} m p bs w :
  List.length bs = 16 -> slice m p bs -> (p + 16 <= mem_length m)%N -> w < 2 ->
  load m p (N.of_nat (8*w)) 8%N = Some (firstn 8 (skipn (8*w) bs)).
Proof.
  intros L S B W. unfold load.
  assert (B' : (p + (N.of_nat (8*w) + 8) <= mem_length m)%N) by lia.
  rewrite (proj2 (N.leb_le _ _) B').
  apply slice_read.
  - rewrite length_firstn, length_skipn. change (ssrnat.nat_of_bin 8) with 8. lia.
  - intros i Hi. rewrite length_firstn, length_skipn in Hi.
    rewrite nth_error_firstn, nth_error_skipn.
    destruct (Nat.ltb_spec i 8) as [_|]; [|lia].
    replace (p + N.of_nat (8*w) + N.of_nat i)%N with (p + N.of_nat (8*w + i))%N by lia.
    apply S. lia.
Qed.

Lemma eq64_bit bs w c :
  (0 <= c < 2^64)%Z ->
  wasm_bool (app_relop (Relop_i ROI_eq) (VAL_int64 (Protocol.word64 bs w)) (VAL_int64 (I64.repr c))) =
  wasm_bool (Z.eqb (P.field bs w) c).
Proof.
  intro Hc. pose proof (Protocol.field_range bs w) as Hz.
  change (app_relop (Relop_i ROI_eq) (VAL_int64 (Protocol.word64 bs w)) (VAL_int64 (I64.repr c)))
    with (I64.eq (I64.repr (P.field bs w)) (I64.repr c)).
  unfold I64.eq.
  rewrite !I64.unsigned_repr by (change I64.max_unsigned with (2^64 - 1)%Z; lia).
  destruct (Coqlib.zeq (P.field bs w) c); destruct (Z.eqb_spec (P.field bs w) c);
    try congruence; reflexivity.
Qed.

Lemma and_wasm_bool a b :
  I32.and (wasm_bool a) (wasm_bool b) = wasm_bool (a && b)%bool.
Proof. destruct a, b; reflexivity. Qed.

Lemma b8_repr_i32_repr b :
  (0 <= b < 256)%Z ->
  B8.repr (I32.unsigned (I32.repr b)) = B8.repr b.
Proof.
  intro Hb. rewrite I32.unsigned_repr by (change I32.max_unsigned with (2^32 - 1)%Z; lia).
  reflexivity.
Qed.

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Lemma inner_local_get goal hs s caller inner j v rest tail :
  lookup_N (f_locs inner) j = Some v ->
  finishes goal (running hs s caller inner (AI_label 0 [] (v_to_e v :: rest) :: tail)) ->
  finishes goal (running hs s caller inner
    (AI_label 0 [] (AI_basic (BI_local_get j) :: rest) :: tail)).
Proof.
  intros Hj Hnext.
  eapply WhirSteps.inner_changing_step with (i := BI_local_get j) (before := []) (after := rest);
    [reflexivity | exact I | | | exact Hnext].
  - exact (local_get_step (hs, s) inner j v [] rest Hj).
  - intros hs' s' f' es' Hstep.
    destruct (step_focus _ _ _ _ _ _ _ _ Hstep) as (b & r & a & Hf & Hallowed).
    cbn in Hf. injection Hf as <- <- <-.
    destruct Hallowed as (-> & -> & -> & v' & Hv & ->).
    rewrite Hj in Hv. injection Hv as <-. repeat split.
Qed.

Lemma inner_store8 goal hs s t caller inner q i x rest tail :
  smem_store_packed s (f_inst inner) (offset q) (N.of_nat i) (VAL_int32 x) Tp_i8 = Some t ->
  finishes goal (running hs t caller inner (AI_label 0 [] rest :: tail)) ->
  finishes goal (running hs s caller inner
    (AI_label 0 [] (i32_value q :: i32_value x :: AI_basic (Protocol.store8 i) :: rest) :: tail)).
Proof.
  intros W Hnext.
  eapply WhirSteps.inner_changing_step with (i := Protocol.store8 i)
    (before := [i32_value q; i32_value x]) (after := rest);
    [reflexivity | exact I | | | exact Hnext].
  - eapply r_label with (lh := LH_base [] rest)
      (es := [i32_value q; i32_value x; AI_basic (Protocol.store8 i)]) (es' := []);
      try reflexivity.
    apply r_store_packed_success; [exact W | reflexivity].
  - intros hs' s' f' es' H.
    destruct (invert_step _ _ _ _ _ _ _ _ H [i32_value q; i32_value x]
      (AI_basic (Protocol.store8 i)) rest eq_refl I)
      as (pre & pop & push & E & -> & [-> ->] & a & v & -> & M).
    change ([] ++ [i32_value q; i32_value x] = pre ++ [i32_value a; num v]) in E.
    apply app_two in E as (<- & X & Y). injection X as <-. injection Y as <-.
    cbn [memarg_offset Protocol.store8] in M. rewrite W in M.
    destruct M as [-> ->]. repeat split.
Qed.

Definition stored_range (ma : memaddr) (o : I32.int) (off : nat) (bs : list Z)
    (s t : store_record) :=
  untouched ma s t /\ exists before after,
    lookup_N (s_mems s) ma = Some before /\ lookup_N (s_mems t) ma = Some after /\
    meminst_type after = meminst_type before /\ mem_length after = mem_length before /\
    (forall i, i < List.length bs ->
      mem_lookup (offset o + N.of_nat (off + i))%N (meminst_data after) =
        Some (B8.repr (nth i bs 0%Z))) /\
    (forall x, (x < offset o + N.of_nat off \/
                offset o + N.of_nat (off + List.length bs) <= x)%N ->
      mem_lookup x (meminst_data after) = mem_lookup x (meminst_data before)).

Lemma write_bytes_run goal hs caller inner o ma rest tail :
  lookup_N (f_locs inner) 2%N = Some (word o) ->
  inst_mems (f_inst inner) = [ma] ->
  forall bs off s m,
  lookup_N (s_mems s) ma = Some m ->
  (offset o + N.of_nat (off + List.length bs) <= mem_length m)%N ->
  Forall (fun b => (0 <= b < 256)%Z) bs ->
  (forall t, stored_range ma o off bs s t ->
    finishes goal (running hs t caller inner (AI_label 0 [] rest :: tail))) ->
  finishes goal (running hs s caller inner
    (AI_label 0 [] (List.map AI_basic (write_bytes_from off bs) ++ rest) :: tail)).
Proof.
  intros Ho Mi. induction bs as [| b bs IH]; intros off s m Ms Bound Hrng K.
  - cbn [write_bytes_from List.map app]. apply K.
    unfold stored_range, untouched. split; [repeat split; intros; reflexivity |].
    exists m, m. split; [exact Ms |]. split; [exact Ms |].
    split; [reflexivity |]. split; [reflexivity |].
    split; [intros i Hi; cbn in Hi; lia |]. intros; reflexivity.
  - inversion Hrng as [| ? ? Hb Hbs]; subst.
    cbn [write_bytes_from List.map app List.length] in *.
    apply (inner_local_get _ hs s caller inner 2%N (word o)); [exact Ho |].
    destruct (store_byte s (f_inst inner) ma m (offset o) (N.of_nat off) (I32.repr b) Mi Ms ltac:(lia))
      as (t & m' & Hst & U & Mt & T & Lm & At & Other).
    apply (inner_store8 _ hs s t caller inner o off (I32.repr b)); [exact Hst |].
    apply (IH (S off) t m' Mt ltac:(rewrite Lm; lia) Hbs).
    intros t' (U' & before & after & Bt & At' & Ty & Le & In & Out).
    rewrite Mt in Bt. injection Bt as <-.
    apply K. split; [exact (untouched_trans _ _ _ _ U U') |].
    exists m, after. split; [exact Ms |]. split; [exact At' |].
    split; [congruence |]. split; [congruence |]. split.
    + intros [| i] Hi; cbn [List.length] in Hi.
      * rewrite Nat.add_0_r. cbn [nth].
        rewrite Out by lia. rewrite At, b8_repr_i32_repr by exact Hb. reflexivity.
      * cbn [nth].
        replace (off + S i) with (S off + i) by lia.
        exact (In i ltac:(lia)).
    + intros x Hx. cbn [List.length] in Hx. rewrite Out by lia. apply Other. lia.
Qed.

Lemma stored_range_to_written ma o resp s t :
  stored_range ma o 0 resp s t ->
  W.written ma o (List.map B8.repr resp) s t.
Proof.
  intros ((F & Tb & G & El & D & Len & Oth) & before & after & Bs & At & Ty & Le & In & Out).
  unfold W.written. do 7 (split; [assumption |]).
  exists before, after. split; [exact Bs |]. split; [exact At |].
  split; [exact Ty |]. split; [exact Le |]. split.
  - apply slice_read; [reflexivity |]. intros i Hi.
    rewrite length_map in Hi.
    fold (offset o). specialize (In i Hi). cbn [Nat.add] in In.
    rewrite In, nth_error_map, (nth_error_nth' resp 0%Z Hi). reflexivity.
  - intros x Hx. rewrite length_map in Hx.
    apply Out. unfold offset. pose proof (I32.unsigned_range o). lia.
Qed.

Lemma entries_run goal hs s caller inner ma m p l q n r k bs :
  lookup_N (f_locs inner) 0%N = Some (word p) ->
  lookup_N (f_locs inner) 2%N = Some (word q) ->
  inst_mems (f_inst inner) = [ma] ->
  lookup_N (s_mems s) ma = Some m ->
  smem s (f_inst inner) = Some m ->
  (forall w, w < 2 ->
    load m (offset p) (N.of_nat (8*w)) 8%N = Some (firstn 8 (skipn (8*w) bs))) ->
  (offset q + 19 <= mem_length m)%N ->
  W.regions p l q n r k ->
  (W.capacity <= I32.unsigned n)%Z ->
  read_bytes m (Z.to_N (I32.unsigned p)) 16 = Some bs ->
  List.length bs = 16 ->
  (forall t result,
    W.outcome ma p l q n r k s t result ->
    goal (hs, t, caller, v_to_e_list [word result])) ->
  forall es,
  Forall entry_ok es ->
  (forall e, In e entries -> ~ In e es ->
     let '(en, er, _) := e in ~ (P.field bs 0 = en /\ P.field bs 1 = er)) ->
  finishes goal (running hs s caller inner
    (List.map AI_basic (flat_map entry_code es ++ reject_code))).
Proof.
  intros Hp Hq Mi Ms Sm Loads Bq V Cap Rb Lb Hgoal.
  induction es as [| [[en er] resp] rest IH]; intros Hok Hprev.
  - (* No entry matched: execute reject_code and return 1. *)
    assert (Hshape : W.derive_config (P.field bs 0) (P.field bs 1) = W.WhirShape).
    { apply not_in_entries_whir_shape. intros n0 r0 resp0 Hin.
      exact (Hprev (n0, r0, resp0) Hin ltac:(simpl; tauto)). }
    cbn [flat_map app reject_code List.map].
    change (AI_basic (BI_local_get 2%N) ::
      AI_basic (BI_const_num (VAL_int32 (I32.repr 1))) ::
      AI_basic (Protocol.store8 0) ::
      [AI_basic (BI_const_num (VAL_int32 (I32.repr 1)))])
      with (v_to_e_list [] ++ AI_basic (BI_local_get 2%N) ::
        AI_basic (BI_const_num (VAL_int32 (I32.repr 1))) ::
        AI_basic (Protocol.store8 0) ::
        [AI_basic (BI_const_num (VAL_int32 (I32.repr 1)))]).
    apply (local_get_code _ (step _) hs s caller inner [] 2%N (word q)); [exact Hq |].
    destruct (store_byte s (f_inst inner) ma m (offset q) 0%N (I32.repr 1) Mi Ms ltac:(lia))
      as (t & m' & Hst & U & Mt & T & Lm & At & Other).
    apply (Protocol.store8_code _ hs s t caller inner [] q 0 (I32.repr 1)); [exact Hst |].
    cbn [v_to_e_list app].
    apply (returned _ (step _) hs t caller _ (word (I32.repr 1))).
    intro Hstop. apply done; [| exact Hstop].
    apply Hgoal. right; right. split; [exact V |]. split; [exact Cap |].
    exists m, bs. split; [exact Ms |]. split; [exact Rb |]. split; [exact Lb |].
    unfold W.response. rewrite Hshape. cbn [W.report List.map List.length].
    split; [reflexivity |].
    destruct U as (F & Tb & G & El & D & Len & Oth).
    unfold W.written. do 7 (split; [assumption |]).
    exists m, m'. split; [exact Ms |]. split; [exact Mt |].
    split; [exact T |]. split; [exact Lm |]. split.
    + apply slice_read; [reflexivity |]. intros [| i] Hi; cbn [List.length] in Hi; [| lia].
      fold (offset q). rewrite N.add_0_r. rewrite N.add_0_r in At.
      rewrite At, b8_repr_i32_repr by lia. reflexivity.
    + intros x Hx. cbn [List.length] in Hx. apply Other. unfold offset. pose proof (I32.unsigned_range q). lia.
  - (* Test entry (en, er, resp). *)
    inversion Hok as [| ? ? Hentry Hrest]; subst.
    destruct Hentry as (Hn & Hr & Hresp & Hlen & Hrng).
    cbn [flat_map]. rewrite <- app_assoc, map_app.
    cbn [entry_code List.map app].
    set (tail := List.map AI_basic (flat_map entry_code rest ++ reject_code)).
    change (AI_basic (BI_local_get 0%N) :: ?x) with (v_to_e_list [] ++ AI_basic (BI_local_get 0%N) :: x).
    apply (local_get_code _ (step _) hs s caller inner [] 0%N (word p)); [exact Hp |].
    apply (Protocol.load_code _ hs s caller inner [] p 0%N m (firstn 8 (skipn 0 bs)));
      [exact Sm | exact (Loads 0 ltac:(lia)) |].
    apply (Protocol.rel64_code _ hs s caller inner [] (Protocol.word64 bs 0) (I64.repr en) ROI_eq).
    rewrite eq64_bit by exact Hn.
    set (b0 := Z.eqb (P.field bs 0) en).
    apply (Protocol.push_value _ hs s caller inner [] (word (wasm_bool b0))).
    apply (local_get_code _ (step _) hs s caller inner [word (wasm_bool b0)] 0%N (word p)); [exact Hp |].
    apply (Protocol.load_code _ hs s caller inner [word (wasm_bool b0)] p 8%N m (firstn 8 (skipn 8 bs)));
      [exact Sm | exact (Loads 1 ltac:(lia)) |].
    apply (Protocol.rel64_code _ hs s caller inner [word (wasm_bool b0)] (Protocol.word64 bs 1) (I64.repr er) ROI_eq).
    rewrite eq64_bit by exact Hr.
    set (b1 := Z.eqb (P.field bs 1) er).
    change (v_to_e_list [word (wasm_bool b0)] ++ ?x) with (v_to_e_list [] ++ i32_value (wasm_bool b0) :: x).
    apply (binop_i32_code _ hs s caller inner [] (wasm_bool b0) (wasm_bool b1) BOI_and
      (I32.and (wasm_bool b0) (wasm_bool b1))); [reflexivity |].
    rewrite and_wasm_bool. cbn [v_to_e_list app].
    apply WhirSteps.if_code.
    destruct (b0 && b1)%bool eqn:Hmatch.
    + (* Matched! *)
      apply andb_prop in Hmatch as [Hb0 Hb1].
      apply Z.eqb_eq in Hb0. apply Z.eqb_eq in Hb1.
      apply WhirSteps.block_code.
      unfold to_e_list. change (@seq.map) with (@List.map). rewrite map_app.
      apply (write_bytes_run _ hs caller inner q ma _ tail Hq Mi resp 0 s m Ms ltac:(lia) Hrng).
      intros t Hst. cbn [List.map].
      apply WhirSteps.inner_br1_result.
      apply Hgoal. right; right. split; [exact V |]. split; [exact Cap |].
      exists m, bs. split; [exact Ms |]. split; [exact Rb |]. split; [exact Lb |].
      unfold W.response. rewrite Hb0, Hb1, <- Hresp.
      split; [rewrite length_map; reflexivity |].
      exact (stored_range_to_written ma q resp s t Hst).
    + (* Did not match: empty block, continue to rest. *)
      apply WhirSteps.block_code.
      unfold to_e_list. cbn [seq.map].
      apply WhirSteps.label_empty_code.
      apply (IH Hrest). intros [[n0 r0] resp0] Hin Hnotin.
      destruct (Z.eq_dec n0 en), (Z.eq_dec r0 er); subst.
      * intros [H1 H2]. subst b0 b1. rewrite H1, H2, !Z.eqb_refl in Hmatch. discriminate.
      * apply (Hprev (en, r0, resp0)); [exact Hin |]. intro Hc. destruct Hc as [Hc | Hc]; [congruence | contradiction].
      * apply (Hprev (n0, er, resp0)); [exact Hin |]. intro Hc. destruct Hc as [Hc | Hc]; [congruence | contradiction].
      * apply (Hprev (n0, r0, resp0)); [exact Hin |]. intro Hc. destruct Hc as [Hc | Hc]; [congruence | contradiction].
Qed.

Lemma whir_run hs s caller a inst ma m p l q n r k :
  lookup_N (s_funcs s) a = Some (FC_func_native P.signature inst whir_function) ->
  inst_mems inst = [ma] -> lookup_N (s_mems s) ma = Some m ->
  mem_length m = (2^32)%N ->
  P.finishes
    (fun final => exists t result,
      final = (hs, t, caller, v_to_e_list [word result]) /\
      W.outcome ma p l q n r k s t result)
    (hs, s, caller, v_to_e_list [word p; word l; word q; word n; word r; word k] ++ [AI_invoke a]).
Proof.
  intros Ha Mi Ms Ml.
  eapply (native_call _ (step _)) with
    (args := [word p; word l; word q; word n; word r; word k]) (defaults := []);
    [exact Ha | reflexivity | reflexivity |].
  apply (Protocol.guard_run _ hs s caller _ [p;l;q;n;r;k] (-2) (zero whir_valid) _
     (~ W.regions p l q n r k) (W.regions p l q n r k)).
  - reflexivity.
  - vm_compute. repeat split; lia.
  - change ((calc Eq (eval [p;l;q;n;r;k] whir_valid) I32.zero = I32.one /\ ~ W.regions p l q n r k) \/
            (calc Eq (eval [p;l;q;n;r;k] whir_valid) I32.zero = I32.zero /\ W.regions p l q n r k)).
    destruct (whir_valid_ok p l q n r k) as [[E V]|[E V]]; rewrite E; [right|left]; now split.
  - intro H. exists s, (I32.repr (-2)). split; [reflexivity |]. left. auto.
  - intro V.
    apply (Protocol.guard_run _ hs s caller _ [p;l;q;n;r;k] (-1) whir_short _
      (I32.unsigned n < W.capacity)%Z (W.capacity <= I32.unsigned n)%Z).
    + reflexivity.
    + vm_compute. repeat split; lia.
    + destruct (less n (I32.repr 19)) as [[E H]|[E H]];
        change (I32.unsigned (I32.repr 19)) with W.capacity in H;
        [left|right]; split; try exact E; lia.
    + intro H. exists s, (I32.repr (-1)). split; [reflexivity |]. right; left. auto.
    + intro Cap.
      assert (Bp : (offset p + 16 <= mem_length m)%N).
      { destruct V as (L & [_ P] & _). unfold offset. rewrite Ml. lia. }
      assert (Bq : (offset q + 19 <= mem_length m)%N).
      { destruct V as (_ & _ & [_ Q] & _). unfold offset, W.capacity in *. rewrite Ml. lia. }
      destruct (slice_exists m (offset p) 16 Bp) as (bs & Lb & Sb).
      assert (Loads : forall w, w < 2 ->
        load m (offset p) (N.of_nat (8*w)) 8%N = Some (firstn 8 (skipn (8*w) bs)))
        by (intros w Hw; exact (read_input_word m (offset p) bs w Lb Sb Bp Hw)).
      assert (M : smem s inst = Some m) by (unfold smem; rewrite Mi; exact Ms).
      unfold to_e_list. change (@seq.map) with (@List.map).
      eapply (entries_run _ hs s caller _ ma m p l q n r k bs);
        [reflexivity | reflexivity | exact Mi | exact Ms | exact M | exact Loads |
         exact Bq | exact V | exact Cap | exact (slice_read m (offset p) bs 16 Lb Sb) |
         exact Lb | intros t res Ho; exists t, res; split; [reflexivity | exact Ho] |
         exact entries_ok |].
      intros e Hin Hnotin. contradiction.
Qed.
End Execution.

Lemma whir_interface : W.interface whir_module.
Proof.
  unfold W.interface. repeat split.
  - constructor.
    + left. reflexivity.
    + constructor.
      * right. exists 0%N. split; [reflexivity |]. left. split; reflexivity.
      * constructor.
  - exists 0%N. right; left; reflexivity.
  - exists 0%N, whir_function. repeat split. left; reflexivity.
Qed.

Theorem config_accepted : WhirContract.config whir_bytes protocol_bytes.
Proof.
  split; [exact Protocol.parameters_accepted |].
  exists whir_module, Protocol.protocol_module.
  split; [exact module_parses |].
  split; [exact Protocol.module_parses |].
  split; [exact whir_interface |].
  intros hfc memory runtime. split.
  - (* Joint linking witness. *)
    pose (pi := Build_moduleinst [P.signature] [0%N] [] [0%N] [] [] [] []).
    pose (inst := Build_moduleinst [P.signature] [0%N; 1%N] [] [0%N] [] [] [] []).
    pose (m := Build_meminst P.limits4G (mem_make (2^32)%N)).
    exists (Build_store_record
              [FC_func_native P.signature pi Protocol.parameters_function;
               FC_func_native P.signature inst whir_function]
              [] [m] [] [] []), inst, 1%N, 0%N.
    unfold W.linked. split; [reflexivity |]. split.
    + exists [0%N], [1%N]. split; [reflexivity |]. split.
      * constructor; [exists (FC_func_native P.signature pi Protocol.parameters_function); now split | constructor].
      * split.
        -- constructor; [exists P.signature; now split | constructor].
        -- exists pi, 0%N. split.
           ++ unfold P.linked. split; [reflexivity |]. split.
              ** constructor; [exists P.signature; now split | constructor].
              ** split; [reflexivity |]. split.
                 --- exists m. split; [reflexivity |]. split; [reflexivity |].
                     exact (mem_make_length (2^32)%N).
                 --- exists 0%N. split; [left; reflexivity | reflexivity].
           ++ constructor; [intro; reflexivity | constructor].
    + split; [reflexivity |]. split.
      * exists m. split; [reflexivity |]. split; [reflexivity |].
        exact (mem_make_length (2^32)%N).
      * exists 1%N. split; [left; reflexivity | reflexivity].
  - (* Every linked invocation satisfies whir_run. *)
    intros s inst a ma (_ & (imported & own & Hfuncs & Himp & Hown & _) & Mi & (m & Ms & _ & Ml) & i & Export & Addr)
      hs caller p l q n r k.
    destruct Export as [E | []]. injection E; intros; subst.
    inversion Himp as [| ty0 a0 imp_tys imp_rest _ Himp_nil]; subst.
    inversion Himp_nil; subst.
    inversion Hown as [| fn0 a1 own_fns own_rest Entry Hown_nil]; subst.
    inversion Hown_nil; subst.
    rewrite Hfuncs in Addr. cbn in Addr. injection Addr as ->.
    destruct Entry as (ty & Ty & Fn). cbn in Ty. injection Ty as <-.
    exact (whir_run hs s caller a inst ma m p l q n r k Fn Mi Ms Ml).
Qed.
