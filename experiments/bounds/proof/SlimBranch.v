(** Finite clock refinement of Galette word_to_stackProof. See wordstack.py. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.num.extra_theories Require Import bit.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.rich_list Require Import lastn.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words byte.
From Galette.HOL.src.n_bit.words Require Import lemmas fcp_defs.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist sptree.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.misc.misc Require Import fromList2.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend.reg_alloc Require Import reg_alloc parmove.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.
From Galette.cakeml.compiler.backend Require Import backend_common stackLang.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend Require Import word_to_stack.
From Galette.cakeml.compiler.backend.semantics Require Import wordConvs.
From Galette.cakeml.compiler.backend.semantics Require wordSem.
From Galette.cakeml.compiler.backend.semantics.wordProps Require stack_swap stack_max clock dec_clock.
From Galette.cakeml.compiler.backend.semantics Require Import stackSem stackProps.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require Import basic compile_props state_rel gc stack_rel moves inst comp_lemmas syntax.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.

From Candidate Require Import SlimPrice SlimSimple.
Lemma wev_seq {a c ffi_t} (c1 c2 : wordLang.prog a) (s : wordSem.state a c ffi_t) :
  wordSem.evaluate (wordLang.Seq c1 c2, s) =
  let '(res, s1) := wordSem.evaluate (c1, s) in
  if bool_decide (res = NONE) then wordSem.evaluate (c2, s1) else (res, s1).
Proof. rewrite wordSem.evaluate_eqn. cbn [wordSem.evaluate_body]. rewrite wordSem.fix_clock_evaluate. reflexivity. Qed.

Lemma pac_seq {a} k (c1 c2 : wordLang.prog a) :
  is_true (post_alloc_conventions k (wordLang.Seq c1 c2)) ->
  is_true (post_alloc_conventions k c1) /\ is_true (post_alloc_conventions k c2).
Proof.
  unfold post_alloc_conventions. cbn [wordLang.every_var wordLang.every_stack_var call_arg_convention].
  intros H. to_prop. unfold is_true. rewrite !andb_true_iff. tauto.
Qed.

Section SeqCase.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t).

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "Seq" *)
Lemma comp_correct_Seq ac c1 c2 s :
  (forall y, wordSem.eval_lt y (wordLang.Seq c1 c2, s) -> comp_goal ac y) ->
  comp_goal ac (wordLang.Seq c1 c2, s).
Proof.
  intros IH. goal_intro. rewrite wev_seq in Hev.
  destruct (wordSem.evaluate (c1, s)) as [res' s1'] eqn:E1.
  pose proof (wordSem.evaluate_clock _ _ _ _ E1) as [Hc1 Ht1].
  destruct (pac_seq _ _ _ Hpac) as [Hpac1 Hpac2]. cbn [flat_exp_conventions] in Hflat. apply andb_prop in Hflat as [Hfl1 Hfl2].
  cbn [wordLang.max_var] in Hmax. rewrite MAX_lt_iff in Hmax. destruct Hmax as [Hm1 Hm2].
  cbn [comp] in Hcomp.
  destruct (comp ac false c1 (bs, n) (k, (f, f'))) as [q1 [bs1 n1]] eqn:Ec1.
  destruct (comp ac false c2 (bs1, n1) (k, (f, f'))) as [q2 [bs2 n2]] eqn:Ec2.
  injection Hcomp as <- <- <-.
  pose proof (comp_IMP_isPREFIX _ _ _ _ _ _ _ Ec1) as Hp1. pose proof (comp_IMP_isPREFIX _ _ _ _ _ _ _ Ec2) as Hp2.
  cbn [FST fst] in Hp1, Hp2.
  destruct (comp_IMP_LENGTH _ _ _ _ _ _ _ (conj Ec1 Hbs1)) as [HL1 HE1]. cbn [FST SND fst snd] in HL1, HE1.
  cbn [get_labels] in Hlab.
  assert (Hlab1 : get_labels q1 SUBSET loc_check (code t)) by (intros x Hx; apply Hlab; left; exact Hx).
  assert (Hlab2 : get_labels q2 SUBSET loc_check (code t)) by (intros x Hx; apply Hlab; right; exact Hx).
  pose proof H as HS0. sr_destr HS0.
  destruct (IH (c1, s)) with k f f' res' s1' t bs n bs1 n1 q1 lens as (ck & Paid1 & t1 & res1 & Eq1 & HR1).
  { right. split; [reflexivity|]. right. split; [reflexivity|]. cbn [wordSem.psize fst]. lia. }
  { split; [exact E1|]. split; [destruct (bool_decide (res' = NONE)) eqn:Eb; [apply bool_decide_spec in Eb; congruence|injection Hev as <- _; exact Hres]|].
    split; [exact H|]. split; [exact Hpac1|]. split; [exact Hfl1|]. split; [exact Ec1|].
    split; [exact Hbs1|]. split; [exact Hbs2|]. split; [eapply isPREFIX_TRANS; split; eassumption|].
    split; [exact Hlab1|exact Hm1]. }
  destruct (bool_decide (res' = NONE)) eqn:Eb.
  - apply bool_decide_spec in Eb. subst res'.
    destruct (decide (res1 = NONE)) as [->|Hr1].
    + cbn [option_map] in HR1. rewrite bd_neq_false in HR1.
      pose proof (stack_swap.evaluate_stack_swap c1 s) as Hsw. rewrite E1 in Hsw. destruct Hsw as (_ & Hhnd & _).
      pose proof (evaluate_mono _ _ _ _ Eq1) as [Hbm Hcd]. stk_fields.
      pose proof HR1 as HS1. sr_destr HS1.
      destruct (IH (c2, s1')) with k f f' res s1 t1 bs1 n1 bs2 n2 q2 lens as (ck' & Paid2 & t2 & res2 & Eq2 & HR2).
      { destruct (N.lt_ge_cases (wordSem.clock s1') (wordSem.clock s)) as [Hlt|Hge].
        - right. split; [exact Ht1|]. left. exact Hlt.
        - right. split; [exact Ht1|]. right. split; [cbn [snd]; lia|]. cbn [wordSem.psize fst]. lia. }
      { split; [exact Hev|]. split; [exact Hres|]. split; [exact HR1|]. split; [exact Hpac2|]. split; [exact Hfl2|].
        split; [exact Ec2|]. split; [exact HL1|].
        pose proof (isPREFIX_LENGTH' _ _ Hbm) as Hlbm.
        split; [lia|]. split.
        - rewrite <- HE1. eapply isPREFIX_TRANS; split; [exact Hpre|]. apply isPREFIX_DROP. exact Hbm.
        - split; [|exact Hm2]. intros x Hx. apply (loc_check_SUBSET _ _ Hcd), Hlab2, Hx. }
      exists (ck + ck'). split; [eapply paid_seq;[exact Hev|exact Paid1|exact Paid2]|]. exists t2, res2. split.
      { rewrite ev_seq. rewrite N.add_assoc.
        assert (Hnt : (NONE : option (stackSem.result a)) <> SOME TimeOut) by discriminate.
        pose proof (evaluate_add_clock ck' q1 (set_clock (clock t + ck) t) NONE t1 (conj Eq1 Hnt)) as Ea.
        stk_fields. rewrite set_clock_set_clock in Ea. rewrite Ea. exact Eq2. }
      rewrite Hhnd in HR2. exact HR2.
    + destruct (bool_decide (OPTION_MAP compile_result NONE <> res1)) eqn:Ec;
        [|apply bdf in Ec; exfalso; apply Ec; cbn [option_map]; intros E; apply Hr1; symmetry; exact E].
      destruct HR1 as (-> & Hio & Hslim).
      exists ck. split;[eapply paid_larger;[|eapply paid_later;[exact Hev|exact Paid1]];cbn [bill depth];lia|]. exists t1, (SOME (Halt (Word (n2w 2)))). split; [rewrite ev_seq, Eq1; reflexivity|].
      rewrite bd_true' by (destruct res as [r|]; [cbn; intros E; injection E as E; apply (compile_result_NOT_2 r Hgd), E|discriminate]).
      split; [reflexivity|]. split.
      * eapply isPREFIX_TRANS; split; [exact Hio|]. eapply clock.evaluate_io_events_mono; exact Hev.
      * eapply stack_max.evaluate_stack_limit_stack_max; split; eassumption.
  - injection Hev as <- <-. exists ck. split; [eapply paid_larger;[|exact Paid1];cbn [bill depth];lia|]. exists t1, res1. split; [|exact HR1].
    rewrite ev_seq, Eq1. destruct res1 as [r1|]; [reflexivity|].
    exfalso. apply bdf in Eb.
    destruct (bool_decide (OPTION_MAP compile_result res' <> NONE)) eqn:Ec.
    + destruct HR1 as [HH1 _]. discriminate.
    + apply bdf in Ec. apply Ec. destruct res'; [discriminate|congruence].
Qed.

End SeqCase.

Lemma ev_if {a c ffi_t} cmp r1 ri (c1 c2 : prog a) (X : stackSem.state a c ffi_t) :
  evaluate (If cmp r1 ri c1 c2, X) =
  match stackSem.get_var r1 X, get_var_imm ri X with
  | SOME x, SOME y =>
      match wordSem.word_cmp cmp x y with
      | SOME true => evaluate (c1, X)
      | SOME false => evaluate (c2, X)
      | NONE => (SOME Error, X)
      end
  | _, _ => (SOME Error, X)
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma pac_if {a} k cmp r1 ri (c1 c2 : wordLang.prog a) :
  is_true (post_alloc_conventions k (wordLang.If cmp r1 ri c1 c2)) ->
  EVEN r1 /\ (forall r, ri = Reg r -> EVEN r) /\
  is_true (post_alloc_conventions k c1) /\ is_true (post_alloc_conventions k c2).
Proof.
  unfold post_alloc_conventions. cbn [wordLang.every_var wordLang.every_stack_var call_arg_convention].
  intros H. unfold is_true in *. rewrite !andb_true_iff in *.
  split; [apply is_phy_var_EVEN; unfold is_true; tauto|].
  split; [intros r ->; apply is_phy_var_EVEN; cbn [wordLang.every_var_imm] in H; unfold is_true; tauto|]. tauto.
Qed.

Section IfCase.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t).

(** Galette-only: the two branches of [If] by the induction hypothesis. *)
Lemma if_ih ac c1 c2 s k f f' lens (T : stackSem.state a c ffi_t) bs n bs1 n1 bs2 n2 q1 q2 (b : bool) res s1 :
  comp_goal ac (c1, s) -> comp_goal ac (c2, s) ->
  wordSem.evaluate (if b then c1 else c2, s) = (res, s1) -> res <> SOME wordSem.Error ->
  state_rel ac k f f' s T lens 0 ->
  is_true (post_alloc_conventions k c1) -> is_true (post_alloc_conventions k c2) ->
  is_true (flat_exp_conventions c1) -> is_true (flat_exp_conventions c2) ->
  comp ac false c1 (bs, n) (k, (f, f')) = (q1, (bs1, n1)) ->
  comp ac false c2 (bs1, n1) (k, (f, f')) = (q2, (bs2, n2)) ->
  LENGTH (append bs) <= n -> n - LENGTH (append bs) <= LENGTH (bitmaps T) ->
  is_true (isPREFIX (append bs2) (DROP (n - LENGTH (append bs)) (bitmaps T))) ->
  get_labels q1 SUBSET loc_check (code T) -> get_labels q2 SUBSET loc_check (code T) ->
  wordLang.max_var c1 < 2 * f' + 2 * k -> wordLang.max_var c2 < 2 * f' + 2 * k ->
  exists ck, paid (if b then c1 else c2) s s1 res ck /\ exists (t1 : stackSem.state a c ffi_t) res1,
    evaluate (if b then q1 else q2, set_clock (clock T + ck) T) = (res1, t1) /\
    comp_res ac k f f' s res s1 t1 res1 lens.
Proof.
  intros IH1 IH2 Hev Hres H Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hb1 Hb2 Hpre Hl1 Hl2 Hm1 Hm2.
  pose proof (comp_IMP_isPREFIX _ _ _ _ _ _ _ Ec2) as Hp. cbn [FST fst] in Hp.
  destruct (comp_IMP_LENGTH _ _ _ _ _ _ _ (conj Ec1 Hb1)) as [HL1 HE1]. cbn [FST SND fst snd] in HL1, HE1.
  destruct b.
  - apply (IH1 k f f' res s1 T bs n bs1 n1 q1 lens).
    split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [exact Hp1|]. split; [exact Hf1|].
    split; [exact Ec1|]. split; [exact Hb1|]. split; [exact Hb2|].
    split; [eapply isPREFIX_TRANS; split; eassumption|]. split; [exact Hl1|exact Hm1].
  - apply (IH2 k f f' res s1 T bs1 n1 bs2 n2 q2 lens).
    split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [exact Hp2|]. split; [exact Hf2|].
    split; [exact Ec2|]. split; [exact HL1|]. split; [lia|].
    split; [rewrite <- HE1; exact Hpre|]. split; [exact Hl2|exact Hm2].
Qed.

End IfCase.

Section IfCase2.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t).

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "If" *)
Lemma comp_correct_If ac cmp r1 ri c1 c2 s :
  (forall y, wordSem.eval_lt y (wordLang.If cmp r1 ri c1 c2, s) -> comp_goal ac y) ->
  comp_goal ac (wordLang.If cmp r1 ri c1 c2, s).
Proof.
  intros IH. goal_intro.
  assert (IH1 : comp_goal ac (c1, s)) by (apply IH; right; split; [reflexivity|]; right; split; [reflexivity|]; cbn; lia).
  assert (IH2 : comp_goal ac (c2, s)) by (apply IH; right; split; [reflexivity|]; right; split; [reflexivity|]; cbn; lia).
  wev Hev.
  destruct (wordSem.get_var r1 s) as [x|] eqn:Ex; [|injection Hev as <- _; congruence].
  destruct (wordSem.get_var_imm ri s) as [y|] eqn:Ey; [|injection Hev as <- _; congruence].
  destruct (wordSem.word_cmp cmp x y) as [b|] eqn:Ecmp; [|injection Hev as <- _; congruence].
  assert (Hevb : wordSem.evaluate (if b then c1 else c2, s) = (res, s1)) by (destruct b; exact Hev).
  destruct (pac_if _ _ _ _ _ _ Hpac) as (He1 & Hei & Hp1 & Hp2).
  cbn [flat_exp_conventions] in Hflat. apply andb_prop in Hflat as [Hf1 Hf2].
  cbn [wordLang.max_var] in Hmax. rewrite max3_lt_iff in Hmax. destruct Hmax as (Hmr & Hm1 & Hm2).
  cbn [comp] in Hcomp.
  destruct (wReg1 r1 (k, (f, f'))) as [x1 r'] eqn:Ew1.
  destruct (comp ac false c1 (bs, n) (k, (f, f'))) as [q1 [bs1 n1]] eqn:Ec1.
  destruct (comp ac false c2 (bs1, n1) (k, (f, f'))) as [q2 [bs2 n2]] eqn:Ec2.
  assert (Hlab' : forall X : prog a, get_labels X SUBSET loc_check (code t) ->
            forall t', is_true (sptree.subspt (code t) (code t')) -> get_labels X SUBSET loc_check (code t'))
    by (intros X HX t' Hs z Hz; apply (loc_check_SUBSET _ _ Hs), HX, Hz).
  destruct ri as [r|imm].
  - destruct (wReg2 r (k, (f, f'))) as [x2 nn] eqn:Ew2. injection Hcomp as <- <- <-.
    cbn [wordSem.get_var_imm] in Ey.
    destruct (evaluate_wStackLoad_wReg1 ac k f f' r1 x1 r' s t lens x) as (T1 & E1 & Hc1 & HT1 & HL1 & HS1 & HB1 & HR1 & Hr'k & G1);
      [split; [exact Ew1|]; split; [exact He1|]; split; [exact Ex|exact H]|].
    destruct (evaluate_wStackLoad_wReg2 ac k f f' r x2 nn s T1 lens y) as (T2 & E2 & Hc2 & HB2 & HT2 & HL2 & HS2 & HR2 & _ & G2);
      [split; [exact Ew2|]; split; [apply Hei; reflexivity|]; split; [exact Ey|exact HT1]|].
    rewrite get_labels_wStackLoad in Hlab. cbn [get_labels] in Hlab.
    pose proof (evaluate_mono _ _ _ _ E1) as [_ Hcd1]. pose proof (evaluate_mono _ _ _ _ E2) as [_ Hcd2].
    edestruct (if_ih ac c1 c2 s k f f' lens T2 bs n bs1 n1 bs2 n2 q1 q2 b res s1 IH1 IH2 Hevb Hres HT2 Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hbs1)
      as (ck & Paid1 & t1 & res1 & Eq & HR).
    + rewrite <- HB2, HB1. exact Hbs2.
    + rewrite <- HB2, HB1. exact Hpre.
    + apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_introl Hx0))). apply (subspt_trans _ _ _ (conj Hcd1 Hcd2)).
    + apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_intror Hx0))). apply (subspt_trans _ _ _ (conj Hcd1 Hcd2)).
    + exact Hm1.
    + exact Hm2.
    + exists ck. split;[eapply paid_larger;[|exact Paid1];
       match goal with |- bill (if ?b then _ else _) <= _ /\ _ => destruct b end; cbn [bill depth];lia|]. exists t1, res1. split; [|exact HR].
      rewrite wStackLoad_append, (load_clock _ _ _ _ _ E1), (load_clock _ _ _ _ _ E2), ev_if.
      unfold stackSem.get_var in *. stk_fields. rewrite (HR2 r' Hr'k), G1. cbn [get_var_imm]. unfold stackSem.get_var. stk_fields.
      rewrite G2, Ecmp. rewrite Hc1, Hc2 in *. destruct b; exact Eq.
  - cbn [wordSem.get_var_imm] in Ey. injection Ey as <-.
    destruct (valid_imm ac (inr cmp) imm) eqn:Ev; injection Hcomp as <- <- <-.
    + destruct (evaluate_wStackLoad_wReg1 ac k f f' r1 x1 r' s t lens x) as (T1 & E1 & Hc1 & HT1 & HL1 & HS1 & HB1 & HR1 & Hr'k & G1);
        [split; [exact Ew1|]; split; [exact He1|]; split; [exact Ex|exact H]|].
      rewrite get_labels_wStackLoad in Hlab. cbn [get_labels] in Hlab.
      pose proof (evaluate_mono _ _ _ _ E1) as [_ Hcd1].
      edestruct (if_ih ac c1 c2 s k f f' lens T1 bs n bs1 n1 bs2 n2 q1 q2 b res s1 IH1 IH2 Hevb Hres HT1 Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hbs1)
        as (ck & Paid1 & t1 & res1 & Eq & HR).
      * rewrite HB1. exact Hbs2.
      * rewrite HB1. exact Hpre.
      * apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_introl Hx0))). exact Hcd1.
      * apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_intror Hx0))). exact Hcd1.
      * exact Hm1.
      * exact Hm2.
      * exists ck. split;[eapply paid_larger;[|exact Paid1];
       match goal with |- bill (if ?b then _ else _) <= _ /\ _ => destruct b end; cbn [bill depth];lia|]. exists t1, res1. split; [|exact HR].
        rewrite (load_clock _ _ _ _ _ E1), ev_if.
        unfold stackSem.get_var in *. stk_fields. rewrite G1. cbn [get_var_imm].
        rewrite Ecmp. rewrite Hc1 in *. destruct b; exact Eq.
    + cbn [fst] in *.
      destruct (evaluate_const_inst ac k f f' s t lens 0 imm H) as (T0 & E0 & Hc0 & HT0 & HL0 & HS0' & G0).
      destruct (evaluate_wStackLoad_wReg1 ac k f f' r1 x1 r' s T0 lens x) as (T1 & E1 & Hc1 & HT1 & HL1 & HS1 & HB1 & HR1 & Hr'k & G1);
        [split; [exact Ew1|]; split; [exact He1|]; split; [exact Ex|exact HT0]|].
      cbn [get_labels] in Hlab. rewrite get_labels_wStackLoad in Hlab. cbn [get_labels] in Hlab.
      pose proof (evaluate_mono _ _ _ _ E0) as [HB0 Hcd0]. pose proof (evaluate_mono _ _ _ _ E1) as [_ Hcd1].
      assert (HB0' : bitmaps T0 = bitmaps t) by (rewrite ev_inst, inst_const in E0; injection E0 as <-; reflexivity).
      edestruct (if_ih ac c1 c2 s k f f' lens T1 bs n bs1 n1 bs2 n2 q1 q2 b res s1 IH1 IH2 Hevb Hres HT1 Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hbs1)
        as (ck & Paid1 & t1 & res1 & Eq & HR).
      * rewrite HB1, HB0'. exact Hbs2.
      * rewrite HB1, HB0'. exact Hpre.
      * apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_intror (or_introl Hx0)))). apply (subspt_trans _ _ _ (conj Hcd0 Hcd1)).
      * apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_intror (or_intror Hx0)))). apply (subspt_trans _ _ _ (conj Hcd0 Hcd1)).
      * exact Hm1.
      * exact Hm2.
      * exists ck. split;[eapply paid_larger;[|exact Paid1];
       match goal with |- bill (if ?b then _ else _) <= _ /\ _ => destruct b end; cbn [bill depth];lia|]. exists t1, res1. split; [|exact HR].
        rewrite ev_seq, evaluate_const_inst_clock, E0. cbn [PAIR_MAP I FST SND fst snd].
        rewrite (load_clock _ _ _ _ _ E1), ev_if.
        unfold stackSem.get_var in *. stk_fields. rewrite G1. cbn [get_var_imm]. unfold stackSem.get_var. stk_fields.
        pose proof (HR1 (k + 1) ltac:(lia)) as G0'. unfold stackSem.get_var in G0'. rewrite G0', G0.
        rewrite Ecmp. rewrite Hc0, Hc1 in *. destruct b; exact Eq.
Qed.

End IfCase2.

