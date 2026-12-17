From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String.
From Wasm Require Import bytes datatypes operations opsem binary_format_parser.
From PQAI Require Import Steps Determinacy Termination ArtifactBytes.
From Specs Require Import FieldEContract.
Import ListNotations.
Local Open Scope list_scope.

From PQAI Require Import FieldESteps.
From PQAI Require Import FieldEGuards FieldEMemory.

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* Termination.running_step specialized to a step that can update the store. *)
Lemma changing_step goal t hs s caller inner code next before i after :
  focus code = Some (before, AI_basic i, after) -> straight i ->
  reduce hs s inner code hs t inner next ->
  (forall hs' s' f' es', reduce hs s inner code hs' s' f' es' ->
     hs' = hs /\ s' = t /\ f' = inner /\ es' = next) ->
  finishes goal (running hs t caller inner next) ->
  finishes goal (running hs s caller inner code).
Proof.
  intros Hfocus Hi Hstep Hunique. apply (forced _ (step _)).
  - now apply wrapper_step.
  - intros [[[hs' s'] f'] es'] Hframe.
    destruct (step_focus _ _ _ _ _ _ _ _ Hframe) as (b & r & a & Hf & Hallowed).
    cbn in Hf. injection Hf as <- <- <-. cbn [allowed app] in Hallowed.
    destruct Hallowed as [(-> & inner' & body' & Hlabel & ->) |
      (_ & _ & _ & [[Hc _] | [Hc | (k & hole & vs & jump & Hvs & Hjump & Hc)]])].
    + destruct (step_focus _ _ _ _ _ _ _ _ Hlabel) as (b & r & a & Hf & Hallowed).
      cbn in Hf. injection Hf as <- <- <-. cbn [allowed app] in Hallowed.
      destruct Hallowed as [(code' & Hcode & ->) |
        (_ & _ & _ & [[Hc _] | [Hc | (k & hole & vs & Hvs & Hc)]])].
      * destruct (Hunique _ _ _ _ Hcode) as (-> & -> & -> & ->). reflexivity.
      * exfalso. clear - Hfocus Hc. revert before Hfocus. induction code as [| e code IH]; [discriminate |].
        cbn in Hc. apply andb_prop in Hc as [He Hc]. cbn. rewrite He.
        destruct (focus code) as [[[b r] a] |]; [| discriminate].
        intros before H; injection H as <- -> ->. exact (IH Hc _ eq_refl).
      * subst code. discriminate.
      * exfalso. eapply no_jump; [exact Hfocus | exact Hi | exact Hvs | | exact Hc]. eauto.
    + discriminate.
    + discriminate.
    + exfalso.
      assert (Hnot : is_const jump = false) by (destruct Hjump as [-> | [a ->]]; reflexivity).
      destruct (focus_jump _ hole vs jump Hvs Hnot) as (b & r & a & Hf & Hr).
      rewrite <- Hc in Hf. cbn in Hf. injection Hf as <- <- <-.
      destruct Hr as [<- | (n & es & j & hole' & Hr)].
      * destruct Hjump as [Hj | [a Hj]]; discriminate.
      * injection Hr as _ _ Hcode.
        eapply no_jump; [exact Hfocus | exact Hi | exact Hvs | right; exact Hjump | exact Hcode].
Qed.

Definition read64 off := BI_load T_i64 None (Build_memarg off 3%N).
Definition write64 off := BI_store T_i64 None (Build_memarg off 3%N).
Definition wide bs := VAL_num (VAL_int64 (limb_value bs)).

Lemma load_code goal hs s caller inner vs p off m bs tail :
  smem s (f_inst inner) = Some m ->
  load m (offset p) off 8%N = Some bs ->
  finishes goal (running hs s caller inner (v_to_e_list vs ++ v_to_e (wide bs) :: tail)) ->
  finishes goal (running hs s caller inner
    (v_to_e_list vs ++ i32_value p :: AI_basic (read64 off) :: tail)).
Proof.
  intros M L. eapply (running_step _ (step _)) with (i := read64 off); [|exact I| |].
  - rewrite focus_values. reflexivity.
  - eapply r_label with (lh := LH_base vs tail)
      (es := [i32_value p; AI_basic (read64 off)]) (es' := [v_to_e (wide bs)]);
      try reflexivity.
    change (reduce hs s inner [i32_value p; AI_basic (read64 off)]
      hs s inner [num (VAL_int64 (limb_value bs))]).
    rewrite <- loaded. eapply r_load_success; [exact M|exact L].
  - intros hs' s' f' es' H.
    assert (F : focus (v_to_e_list vs ++ i32_value p :: AI_basic (read64 off) :: tail) =
      Some (v_to_e_list vs ++ [i32_value p], AI_basic (read64 off), tail))
      by (rewrite focus_values; reflexivity).
    destruct (invert_step _ _ _ _ _ _ _ _ H _ _ _ F I)
      as (pre & pop & push & E & -> & [-> ->] & -> & x & m' & -> & M' & ->).
    apply app_inj_tail in E as [<- V]. injection V as <-.
    rewrite M in M'. injection M' as <-.
    cbn [memarg_offset tnum_length]. rewrite L, loaded. repeat split.
Qed.

Lemma store_code goal hs s t caller inner vs q off x tail :
  smem_store s (f_inst inner) (offset q) off (VAL_int64 x) T_i64 = Some t ->
  finishes goal (running hs t caller inner (v_to_e_list vs ++ tail)) ->
  finishes goal (running hs s caller inner
    (v_to_e_list vs ++ i32_value q :: i64_value x :: AI_basic (write64 off) :: tail)).
Proof.
  intro W. eapply changing_step with (i := write64 off); [|exact I| |].
  - rewrite focus_values. reflexivity.
  - eapply r_label with (lh := LH_base vs tail)
      (es := [i32_value q; i64_value x; AI_basic (write64 off)]) (es' := []);
      try reflexivity.
    apply r_store_success. exact W.
  - intros hs' s' f' es' H.
    assert (F : focus (v_to_e_list vs ++ i32_value q :: i64_value x :: AI_basic (write64 off) :: tail) =
      Some (v_to_e_list vs ++ [i32_value q; i64_value x], AI_basic (write64 off), tail))
      by (rewrite focus_values; reflexivity).
    destruct (invert_step _ _ _ _ _ _ _ _ H _ _ _ F I)
      as (pre & pop & push & E & -> & [-> ->] & a & v & -> & M).
    apply app_two in E as (<- & X & Y). injection X as <-. injection Y as <-.
    cbn [memarg_offset] in M. rewrite W in M. destruct M as [-> ->]. repeat split.
Qed.
End Execution.
Definition copy_body :=
  [BI_local_get 2%N; BI_local_get 0%N; read64 0%N;
   BI_local_get 2%N; BI_local_get 0%N; read64 8%N;
   BI_local_get 2%N; BI_local_get 0%N; read64 16%N;
   write64 16%N; write64 8%N; write64 0%N;
   BI_const_num (VAL_int32 (I32.repr 24))].

Definition guard error test :=
  BI_const_num (VAL_int32 (I32.repr error)) ::
    (compile test ++ [BI_br_if 0%N; BI_drop]).

Definition codec_function :=
  Build_module_func 0%N [] (guard (-2) (zero valid) ++ guard (-1) short ++ copy_body).

Definition codec_module :=
  Build_module [signature] [codec_function] [] [] [] [] [] None [memory_import]
    [Build_module_export (list_byte_of_string "e_codec") (MED_func 0%N)].

(* This equality checks both guard compilations and the memory offsets
   against the actual bytes emitted by wasm-tools. *)
Lemma module_parses : run_parse_module e_bytes = Some codec_module.
Proof. vm_compute. reflexivity. Qed.

Section Run.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Lemma copy_run (goal : state -> Prop) hs s caller inner p q ma m :
  lookup_N (f_locs inner) 0%N = Some (word p) ->
  lookup_N (f_locs inner) 2%N = Some (word q) ->
  inst_mems (f_inst inner) = [ma] -> lookup_N (s_mems s) ma = Some m ->
  (offset p + 24 <= mem_length m)%N ->
  (offset q + 24 <= mem_length m)%N ->
  (forall t, written ma p q s t -> goal (hs,t,caller,[i32_value (I32.repr 24)])) ->
  finishes goal (running hs s caller inner (to_e_list copy_body)).
Proof.
  intros P Q Mi Ms BP BQ Hgoal.
  destruct (transfer s (f_inst inner) ma m p q Mi Ms BP BQ)
    as (a & b & c & t1 & t2 & t & A & B & C & S1 & S2 & S3 & W).
  assert (M : smem s (f_inst inner) = Some m) by (unfold smem; rewrite Mi; exact Ms).
  pose (v := word q).
  apply (local_get_code _ (step _) hs s caller inner [] 2%N v); [exact Q|].
  apply (local_get_code _ (step _) hs s caller inner [v] 0%N (word p)); [exact P|].
  apply (load_code _ hs s caller inner [v] p 0%N m a); [exact M|exact A|].
  apply (local_get_code _ (step _) hs s caller inner [v;wide a] 2%N v); [exact Q|].
  apply (local_get_code _ (step _) hs s caller inner [v;wide a;v] 0%N (word p)); [exact P|].
  apply (load_code _ hs s caller inner [v;wide a;v] p 8%N m b); [exact M|exact B|].
  apply (local_get_code _ (step _) hs s caller inner [v;wide a;v;wide b] 2%N v); [exact Q|].
  apply (local_get_code _ (step _) hs s caller inner [v;wide a;v;wide b;v] 0%N (word p)); [exact P|].
  apply (load_code _ hs s caller inner [v;wide a;v;wide b;v] p 16%N m c); [exact M|exact C|].
  apply (store_code _ hs s t1 caller inner [v;wide a;v;wide b] q 16%N (limb_value c)); [exact S1|].
  apply (store_code _ hs t1 t2 caller inner [v;wide a] q 8%N (limb_value b)); [exact S2|].
  apply (store_code _ hs t2 t caller inner [] q 0%N (limb_value a)); [exact S3|].
  apply (returned _ (step _) hs t caller inner (word (I32.repr 24))).
  intro Hstop. apply done; [exact (Hgoal t W)|exact Hstop].
Qed.
Lemma guard_run (goal : state -> Prop) hs s caller inner args error test tail (P Q : Prop) :
  f_locs inner = List.map word args ->
  scoped (List.length args) test ->
  ((eval args test = I32.one /\ P) \/ (eval args test = I32.zero /\ Q)) ->
  (P -> goal (hs,s,caller,[i32_value (I32.repr error)])) ->
  (Q -> finishes goal (running hs s caller inner (to_e_list tail))) ->
  finishes goal (running hs s caller inner (to_e_list (guard error test ++ tail))).
Proof.
  intros Loc Sc D Bad Good.
  unfold guard, to_e_list. cbn [app List.map]. rewrite <- app_assoc. change (@seq.map) with (@List.map). cbn [List.map]. rewrite map_app.
  apply (eval_code _ hs s caller inner args test [word (I32.repr error)]);
    [exact Loc|exact Sc|].
  destruct D as [[E H]|[E H]]; rewrite E.
  - apply (branch_code _ hs s caller inner (I32.repr error) true).
    apply branch_result. now apply Bad.
  - apply (branch_code _ hs s caller inner (I32.repr error) false).
    apply drop_code. now apply Good.
Qed.

Lemma codec_run hs s caller a inst ma m p l q n r k :
  lookup_N (s_funcs s) a = Some (FC_func_native signature inst codec_function) ->
  inst_mems inst = [ma] -> lookup_N (s_mems s) ma = Some m ->
  mem_length m = (2^32)%N ->
  finishes
    (fun final => exists t result,
      final = (hs, t, caller, v_to_e_list [word result]) /\
      outcome ma p l q n r k s t result)
    (hs,s,caller,v_to_e_list [word p;word l;word q;word n;word r;word k] ++ [AI_invoke a]).
Proof.
  intros Ha Mi Ms Ml.
  eapply (native_call _ (step _)) with
    (args := [word p;word l;word q;word n;word r;word k]) (defaults := []);
    [exact Ha|reflexivity|reflexivity|].
  apply (guard_run _ hs s caller _ [p;l;q;n;r;k] (-2) (zero valid) _
     (~ regions p l q n r k) (regions p l q n r k)).
  - reflexivity.
  - vm_compute. repeat split; lia.
  - change ((calc Eq (eval [p;l;q;n;r;k] valid) I32.zero = I32.one /\ ~ regions p l q n r k) \/
           (calc Eq (eval [p;l;q;n;r;k] valid) I32.zero = I32.zero /\ regions p l q n r k)).
    destruct (valid_ok p l q n r k) as [[E V]|[E V]]; rewrite E; [right|left]; now split.
  - intro H. exists s,(I32.repr (-2)). split; [reflexivity|]. left. auto.
  - intro V.
    apply (guard_run _ hs s caller _ [p;l;q;n;r;k] (-1) short _
      (I32.unsigned n < 24)%Z (24 <= I32.unsigned n)%Z).
    + reflexivity.
    + vm_compute. repeat split; lia.
    + destruct (less n (I32.repr 24)) as [[E H]|[E H]];
        change (I32.unsigned (I32.repr 24)) with 24%Z in H;
        [left|right]; split; try exact E; lia.
    + intro H. exists s,(I32.repr (-1)). split; [reflexivity|]. right; left. auto.
    + intro H. apply (copy_run _ hs s caller _ p q ma m);
        [reflexivity|reflexivity|exact Mi|exact Ms| | |].
      * destruct V as (L & [_ P] & _). unfold offset. rewrite Ml. lia.
      * destruct V as (_ & _ & [_ Q] & _). unfold offset. rewrite Ml. lia.
      * intros t W. exists t,(I32.repr 24). split; [reflexivity|].
        right; right. auto.
Qed.
End Run.

Theorem codec_accepted : FieldEContract.codec e_bytes.
Proof.
  exists codec_module. split; [exact module_parses|]. split.
  - repeat split.
    + constructor; [now left|constructor].
    + exists 0%N, codec_function. repeat split. now left.
  - intros hfc memory runtime. split.
    + pose (inst := Build_moduleinst [signature] [0%N] [] [0%N] [] [] [] []).
      pose (m := Build_meminst limits4G (mem_make (2^32)%N)).
      exists (Build_store_record [FC_func_native signature inst codec_function]
                 [] [m] [] [] []), inst, 0%N, 0%N.
      split; [reflexivity|]. split.
      * exists [], [0%N]. split; [reflexivity|]. split; [constructor|].
        constructor; [exists signature; now split|constructor].
      * split; [reflexivity|]. split.
        -- exists m. split; [reflexivity|]. split; [reflexivity|].
           exact (mem_make_length (2^32)%N).
        -- exists 0%N. split; [now left|reflexivity].
    + intros s inst a ma (_ & (imports & own & Func & Imports & Own) &
        Mi & (m & Ms & _ & Ml) & i & Export & Addr) hs caller p l q n r k.
      destruct Export as [E|[]]. injection E as <-.
      inversion Imports; subst. rewrite Func in Addr.
      inversion Own as [| fn addr rest other Entry Rest]; subst.
      cbn in Addr. injection Addr as ->.
      destruct Entry as (ty & Ty & Fn). cbn in Ty. injection Ty as <-.
      exact (codec_run hs s caller a inst ma m p l q n r k Fn Mi Ms Ml).
Qed.
