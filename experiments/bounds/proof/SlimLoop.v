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

From Candidate Require Import SlimPrice SlimSimple SlimBranch SlimIO.
Lemma wev_loop {a c ffi_t} names (c0 : wordLang.prog a) en (s : wordSem.state a c ffi_t) :
  wordSem.evaluate (wordLang.Loop names c0 en, s) =
  match wordSem.cut_state (names, LN) s with
  | NONE => (SOME wordSem.Error, s)
  | SOME s0 =>
      let '(res, s1) := wordSem.evaluate (c0, s0) in
      if wordSem.cont_loop res then
        (if wordSem.clock s1 =? 0 then (SOME wordSem.TimeOut, wordSem.flush_state true s1)
         else wordSem.evaluate (wordLang.Loop names c0 en, wordSem.dec_clock s1))
      else if bool_decide (res = SOME (wordSem.Break 0)) then
        match wordSem.cut_state (en, LN) s1 with
        | NONE => (SOME wordSem.Error, s1)
        | SOME s2 => (NONE, s2)
        end
      else (wordSem.exit_loop res, s1)
  end.
Proof.
  rewrite wordSem.evaluate_eqn. cbn [wordSem.evaluate_body].
  destruct (wordSem.cut_state (names, LN) s); [|reflexivity]. rewrite wordSem.fix_clock_evaluate. reflexivity.
Qed.

Lemma ev_loop {a c ffi_t} (q : prog a) (X : stackSem.state a c ffi_t) :
  evaluate (Loop q, X) =
  let '(res, s1) := evaluate (q, X) in
  if cont_loop res then
    (if (clock s1 =? 0)%N then (SOME TimeOut, empty_env s1) else evaluate (Loop q, dec_clock s1))
  else (exit_loop res, s1).
Proof. rewrite evaluate_eqn. cbn [evaluate_body]. rewrite fix_clock_evaluate. reflexivity. Qed.

Lemma pac_loop {a} k names (c0 : wordLang.prog a) en :
  is_true (post_alloc_conventions k (wordLang.Loop names c0 en)) -> is_true (post_alloc_conventions k c0).
Proof.
  unfold post_alloc_conventions. cbn [wordLang.every_var wordLang.every_stack_var call_arg_convention].
  intros H. unfold is_true in *. rewrite !andb_true_iff in *. tauto.
Qed.

Lemma dec_clock_set_clock_add {a c ffi_t} (t : stackSem.state a c ffi_t) e :
  clock t <> 0 -> dec_clock (set_clock (clock t + e) t) = set_clock (clock (dec_clock t) + e) (dec_clock t).
Proof. intros Hc. destruct t. unfold dec_clock, set_clock in *. cbn in *. f_equal. lia. Qed.

Lemma wcut_state_fields {a c ffi_t} names (s x : wordSem.state a c ffi_t) :
  wordSem.cut_state names s = SOME x ->
  wordSem.clock x = wordSem.clock s /\ wordSem.termdep x = wordSem.termdep s /\ wordSem.handler x = wordSem.handler s /\
  wordSem.ffi x = wordSem.ffi s /\ wordSem.stack_limit x = wordSem.stack_limit s /\ wordSem.stack_max x = wordSem.stack_max s.
Proof.
  unfold wordSem.cut_state. destruct (wordSem.cut_env _ _); [|discriminate]. intros E. injection E as <-.
  ws_fields. repeat split.
Qed.

Lemma cont_loop_compile_result {a} (q : option (wordSem.result a)) :
  cont_loop (OPTION_MAP compile_result q) = wordSem.cont_loop q.
Proof. destruct q as [[]|]; reflexivity. Qed.

Lemma exit_loop_compile_result {a} (q : option (wordSem.result a)) :
  q <> SOME (wordSem.Break 0) ->
  OPTION_MAP compile_result (wordSem.exit_loop q) = exit_loop (OPTION_MAP compile_result q).
Proof.
  intros Hq. destruct q as [[]|]; try reflexivity. cbn.
  destruct (n =? 0) eqn:E; [apply N.eqb_eq in E; subst; contradiction|reflexivity].
Qed.

Section LoopCase.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t).

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "Loop" *)
Lemma comp_correct_Loop ac names c0 en s :
  (forall y, wordSem.eval_lt y (wordLang.Loop names c0 en, s) -> comp_goal ac y) ->
  comp_goal ac (wordLang.Loop names c0 en, s).
Proof.
  intros IH. goal_intro. pose proof Hcomp as Hcomp0. cbn [comp] in Hcomp.
  destruct (comp ac false c0 (bs, n) (k, (f, f'))) as [q1 [bs1 n1]] eqn:Ec. injection Hcomp as <- <- <-.
  pose proof Hev as Hev0. rewrite wev_loop in Hev.
  destruct (wordSem.cut_state (names, LN) s) as [x|] eqn:Ecut; [|injection Hev as <- _; congruence].
  destruct (wcut_state_fields _ _ _ Ecut) as (Xc & Xt & Xh & Xf & Xsl & Xsm).
  destruct (wordSem.evaluate (c0, x)) as [q r] eqn:Eb.
  destruct (wordSem.evaluate_clock _ _ _ _ Eb) as [Rc Rt].
  pose proof (state_rel_cut_state _ _ _ _ _ _ _ _ _ (conj H Ecut)) as Hx.
  pose proof (pac_loop _ _ _ _ Hpac) as Hpac1. cbn [flat_exp_conventions] in Hflat.
  pose proof Hmax as Hmax0. cbn [wordLang.max_var] in Hmax. rewrite max3_lt_iff in Hmax. destruct Hmax as (_ & Hm1 & _).
  cbn [get_labels] in Hlab.
  pose proof H as HS0. sr_destr HS0.
  assert (Hq : q <> SOME wordSem.Error).
  { intros ->. cbn [wordSem.cont_loop] in Hev. rewrite bool_decide_eq_false_2 in Hev by discriminate.
    injection Hev as <- _. congruence. }
  destruct (IH (c0, x)) with k f f' q r t bs n bs1 n1 q1 lens as (ck & Paid1 & t1 & res1 & Eq1 & HR1).
  { right. split; [exact Xt|]. right. split; [exact Xc|]. cbn [wordSem.psize fst]. lia. }
  { split; [exact Eb|]. split; [exact Hq|]. split; [exact Hx|]. split; [exact Hpac1|]. split; [exact Hflat|].
    split; [exact Ec|]. split; [exact Hbs1|]. split; [exact Hbs2|]. split; [exact Hpre|]. split; [exact Hlab|exact Hm1]. }
  assert (PB : paid (wordLang.Loop names c0 en) s r q ck).
  { eapply transfer; [exact Xc|]. eapply paid_larger;[|exact Paid1]. cbn [bill depth];lia. }
  destruct (decide (OPTION_MAP compile_result q = res1)) as [<-|Hne].
  2:{
    rewrite bd_true' in HR1 by exact Hne. destruct HR1 as (-> & Hio & Hslim).
    exists ck. split.
    { destruct (wordSem.cont_loop q) eqn:EcQ.
      - destruct (wordSem.clock r =? 0).
        + injection Hev as <- <-. eapply waive_payment;[|exact PB];apply free_continue;exact EcQ.
        + eapply paid_later;[exact Hev|].
          intros m W G. specialize (PB m W G). rewrite (free_continue _ EcQ) in PB.
          cbn [wordSem.clock wordSem.dec_clock wordSem.set_clock].
          pose proof (N.mul_le_mono_l _ _ (m+1) (ltac:(lia) : wordSem.clock r - 1 <= wordSem.clock r)).
          cbn [escaping]. lia.
      - destruct (bool_decide (q = SOME (wordSem.Break 0))) eqn:Ebk.
        + destruct (wordSem.cut_state (en,LN) r) as [s2|] eqn:Ec2; injection Hev as <- <-; [|congruence].
          unfold wordSem.cut_state in Ec2. destruct (wordSem.cut_env _ _) as [z|];[|discriminate].
          injection Ec2 as <-. apply bool_decide_spec in Ebk. subst q. eapply waive_payment;[|exact PB];reflexivity.
        + injection Hev as <- <-. apply exit_payment;exact PB. }
    exists t1, (SOME (Halt (Word (n2w 2)))). split; [rewrite ev_loop, Eq1; reflexivity|].
    rewrite bd_true' by (destruct res as [r0|]; [cbn; intros E; injection E as E; apply (compile_result_NOT_2 r0 Hgd), E|discriminate]).
    split; [reflexivity|].
    assert (Hfin : isPREFIX (io_events (wordSem.ffi r)) (io_events (wordSem.ffi s1)) /\
                   the (wordSem.stack_limit s1 + 1) (wordSem.stack_max s1) > wordSem.stack_limit s1).
    { destruct (wordSem.cont_loop q) eqn:EcQ.
      - destruct (wordSem.clock r =? 0).
        + injection Hev as <- <-. unfold wordSem.flush_state. ws_fields. split; [apply isPREFIX_REFL|exact Hslim].
        + split; [exact (clock.evaluate_io_events_mono _ _ _ _ Hev)|].
          exact (stack_max.evaluate_stack_limit_stack_max _ _ _ _ (conj Hev Hslim)).
      - destruct (bool_decide (q = SOME (wordSem.Break 0))) eqn:Ebk.
        + destruct (wordSem.cut_state (en, LN) r) as [s2|] eqn:Ec2; injection Hev as <- <-.
          * destruct (wcut_state_fields _ _ _ Ec2) as (_ & _ & _ & -> & -> & ->). split; [apply isPREFIX_REFL|exact Hslim].
          * congruence.
        + injection Hev as <- <-. split; [apply isPREFIX_REFL|exact Hslim]. }
    destruct Hfin as [Hio2 Hsl2]. split; [eapply isPREFIX_TRANS; split; eassumption|exact Hsl2]. }
  rewrite bd_neq_false in HR1. rewrite Xh in HR1.
  pose proof (cont_loop_compile_result q) as Hclc.
  destruct (wordSem.cont_loop q) eqn:Ecl.
  - assert (HRr : state_rel ac k f f' r t1 lens 0 /\ OPTION_MAP compile_result q <> SOME TimeOut).
    { destruct q as [rq|]; [destruct rq|]; cbn [wordSem.cont_loop] in Ecl; try discriminate Ecl;
        (split; [exact HR1|discriminate]). }
    destruct HRr as [HRr HnT]. pose proof HRr as HS1. sr_destr HS1.
    destruct (wordSem.clock r =? 0) eqn:Erc.
    + injection Hev as <- <-. exists ck. split;[eapply waive_payment;[|exact PB];apply free_continue;exact Ecl|]. exists (empty_env t1), (SOME TimeOut). split.
      { rewrite ev_loop, Eq1, Hclc, <- Hclock0, Erc. reflexivity. }
      cbn [option_map compile_result]. rewrite bd_neq_false.
      unfold wordSem.flush_state, empty_env. ws_fields. stk_fields. split; [symmetry; exact Hffi0|exact Hclock0].
    + apply N.eqb_neq in Erc.
      pose proof (evaluate_mono _ _ _ _ Eq1) as [Hbm Hcd]. stk_fields.
      pose proof (isPREFIX_LENGTH' _ _ Hbm) as Hlbm.
      destruct (IH (wordLang.Loop names c0 en, wordSem.dec_clock r)) with k f f' res s1 (dec_clock t1) bs n bs1 n1 (Loop q1) lens
        as (ck' & Paid2 & t2 & res2 & Eq2 & HR2).
      { right. cbn [snd]. unfold wordSem.dec_clock. ws_fields. split; [congruence|]. left. lia. }
      { split; [exact Hev|]. split; [exact Hres|]. split; [apply state_rel_dec_clock; exact HRr|].
        split; [exact Hpac|]. split; [exact Hflat|]. split; [exact Hcomp0|]. split; [exact Hbs1|].
        unfold dec_clock. stk_fields. split; [lia|].
        split; [eapply isPREFIX_TRANS; split; [exact Hpre|apply isPREFIX_DROP; exact Hbm]|].
        split; [intros z Hz; apply (loc_check_SUBSET _ _ Hcd), Hlab, Hz|exact Hmax0]. }
      exists (ck + ck'). split; [eapply paid_loop;[exact Erc|exact Hev|exact Ecl|exact PB|exact Paid2]|]. exists t2, res2. split.
      { rewrite ev_loop, N.add_assoc.
        pose proof (evaluate_add_clock ck' q1 (set_clock (clock t + ck) t) _ t1 (conj Eq1 HnT)) as Ea.
        stk_fields. rewrite set_clock_set_clock in Ea. rewrite Ea, Hclc. stk_fields.
        replace (clock t1 + ck' =? 0) with false by (symmetry; apply N.eqb_neq; lia).
        rewrite dec_clock_set_clock_add by lia. exact Eq2. }
      assert (Hh2 : wordSem.handler (wordSem.dec_clock r) = wordSem.handler s).
      { unfold wordSem.dec_clock. ws_fields. rewrite (evaluate_cont_loop_handler _ _ _ _ (conj Eb Ecl)). exact Xh. }
      rewrite Hh2 in HR2. exact HR2.
  - destruct (bool_decide (q = SOME (wordSem.Break 0))) eqn:Ebk.
    + apply bool_decide_spec in Ebk. subst q.
      destruct (wordSem.cut_state (en, LN) r) as [s2|] eqn:Ec2; injection Hev as <- <-; [|congruence].
      exists ck. split.
      { unfold wordSem.cut_state in Ec2. destruct (wordSem.cut_env _ _) as [z|];[|discriminate].
        injection Ec2 as <-. eapply waive_payment;[|exact PB];reflexivity. }
      exists t1, NONE. split; [rewrite ev_loop, Eq1; reflexivity|].
      cbn [option_map]. rewrite bd_neq_false. eapply state_rel_cut_state; split; [exact HR1|exact Ec2].
    + apply bdf in Ebk. injection Hev as <- <-.
      exists ck. split;[apply exit_payment;exact PB|]. exists t1, (exit_loop (OPTION_MAP compile_result q)). split; [rewrite ev_loop, Eq1, Hclc; reflexivity|].
      rewrite <- (exit_loop_compile_result q Ebk), bd_neq_false.
      destruct q as [rq|]; [destruct rq|]; cbn [wordSem.exit_loop]; try exact HR1; discriminate Ecl.
Qed.

End LoopCase.


Section ChargeCalls.
Context {a : N} {c F : Type}.
Implicit Types (s t u : wordSem.state a c F) (p q : wordLang.prog a).
Definition ticket d : wordLang.prog a := wordLang.Call None d [] None.
Lemma destination m cd d xs ss args p ss' k n :
 allowance m cd -> lookup k cd = Some (n,p) ->
 wordSem.find_code d xs cd ss = Some (args,(p,ss')) ->
 bill p <= m + levy d /\ depth p<=m.
Proof.
 intros A K E. destruct d as [j|].
 - unfold wordSem.find_code in E. destruct (lookup j cd) as [[q h]|] eqn:Q;[|discriminate].
   destruct (_=?_) in E;[|discriminate]. injection E as _ L _. subst h.
   exact (A _ _ _ Q).
 - specialize (A _ _ _ K). cbn [levy]. unfold fee in A. destruct (_ || _)%bool in A;lia.
Qed.
Lemma enter_payment s t u p k n r ck {z d xs ss args ss'} :
 lookup k (wordSem.code s) = Some (n,p) ->
 wordSem.find_code d xs (wordSem.code s) ss = Some (args,(p,ss')) ->
 wordSem.code t = wordSem.code s ->
 wordSem.clock t + 1 = wordSem.clock s ->
 wordSem.evaluate (p,t) = (r,u) -> paid p t u r ck ->
 paid (ticket d) s u z ck.
Proof.
 intros A Fd B C D E m _ G. pose proof (code_pay _ _ _ _ _ D G) as H.
 rewrite B in H. destruct (destination _ _ _ _ _ _ _ _ _ _ H A Fd) as [L P].
 specialize (E m P G).
 cbn [ticket bill]. rewrite <- C, N.mul_add_distr_l,N.mul_1_r. pose proof (escaping_bound r). lia.
Qed.
Lemma after_payment p q s t u r ck j d :
 wordSem.evaluate (q,t) = (r,u) ->
 paid (ticket d) s t None ck -> paid q t u r j ->
 levy d + bill q <= bill p /\ depth q<=depth p -> paid p s u r (ck+j).
Proof.
 intros E H K B. eapply paid_larger; [|eapply paid_seq;[exact E|exact H|exact K]].
 cbn [ticket bill depth];lia.
Qed.
End ChargeCalls.
