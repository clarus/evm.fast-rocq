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

From Galette.cakeml.compiler.backend.semantics.wordProps Require consts.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.

From Candidate Require Import SlimPrice SlimSimple SlimBranch SlimIO SlimLoop SlimTail SlimReturn.
Section CallRet.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t).

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "Call_returning" *)
Lemma comp_correct_Call_returning ac vs live ret_code l1 l2 dest args h s :
  (forall y, wordSem.eval_lt y (wordLang.Call (SOME (vs, (live, (ret_code, (l1, l2))))) dest args h, s) -> comp_goal ac y) ->
  comp_goal ac (wordLang.Call (SOME (vs, (live, (ret_code, (l1, l2))))) dest args h, s).
Proof.
  intros IH. goal_intro. cbn [comp] in Hcomp.
  destruct (call_dest dest args (k, (f, f'))) as [q0 dest'] eqn:Ecd.
  destruct (wLive live (bs, n) (k, (f, f'))) as [q1 [bs1 n1]] eqn:Ewl.
  destruct (comp ac false ret_code (bs1, n1) (k, (f, f'))) as [q2 [bs2 n2]] eqn:Ec2.
  pose proof (call_ret_convs k f' vs live ret_code l1 l2 dest args h Hpac Hflat Hmax)
    as (Hargs & Hvs & Hpac2 & Hflat2 & Hmax2 & Hlive & Hla & Hlv & Hhcl).
  wev Hev.
  destruct (wordSem.get_vars args s) as [xs|] eqn:Egv; [|injection Hev as <- _; congruence].
  destruct (wordSem.bad_dest_args dest args) eqn:Ebd; [injection Hev as <- _; congruence|].
  cbn [wordSem.add_ret_loc] in Hev.
  destruct (wordSem.find_code dest (Loc l1 l2 :: xs) (wordSem.code s) (wordSem.state_stack_size s))
    as [[args1 [prog ss]]|] eqn:Efc; [|injection Hev as <- _; congruence].
  destruct (⌜domain (FST live) = {}⌝ || negb (ALL_DISTINCT vs)) eqn:Elv; [injection Hev as <- _; congruence|].
  apply orb_false_iff in Elv as [Elv _].
  destruct (wordSem.cut_envs live (wordSem.locals s)) as [envs|] eqn:Ecut; [|injection Hev as <- _; congruence].
  pose proof H as HS0. sr_destr HS0.
  assert (Hf'0 : f' <> 0).
  { destruct (domain_nonempty _ Elv) as [x Hx]. destruct (Hlive x (or_introl Hx)) as (_ & Hx1 & Hx2).
    intros ->. assert (x DIV 2 < k) by (apply N.Div0.div_lt_upper_bound; lia). lia. }
  assert (Hf : f = f' + 1) by (revert Hff; rewrite (proj2 (N.eqb_neq f' 0) Hf'0); auto).
  destruct (call_dest_lemma ac k f f' s t lens dest args q0 dest' xs (SOME (vs, (live, (ret_code, (l1, l2))))))
    as (t4 & E4 & H4 & HL4 & HS4 & Hfc).
  { split; [rewrite Ebd; discriminate|]. split; [exact H|]. split; [exact Ecd|exact Egv]. }
  destruct (Hfc args1 prog ss Efc) as (bs0 & i0 & bs3 & i3 & fs & sp & Ecp & Hi1 & Hi2 & Hi3 & Hthe & Hfind).
  destruct (wfind_code_props _ _ _ _ _ _ _ Efc) as ((p & ar & Elk) & (lx & Hxs) & HLa1 & Hne).
  destruct (Hcode p prog ar Elk) as (Hpac1 & Hflat1 & _).
  pose proof (dec_clock.get_vars_length_lemma _ _ _ Egv) as HLxs.
  pose proof (evaluate_mono _ _ _ _ E4) as [Hbm4 Hcd4]. pose proof (isPREFIX_LENGTH' _ _ Hbm4) as Hlbm4.
  pose proof (comp_IMP_isPREFIX _ _ _ _ _ _ _ Ec2) as Hp2. cbn [FST fst] in Hp2.
  destruct (wLive_LENGTH live (bs, n) (k, (f, f')) q1 (bs1, n1)) as [HLw1 HLw2]; [split; [exact Ewl|exact Hbs1]|].
  cbn [FST SND fst snd] in HLw1, HLw2.
  destruct (comp_IMP_LENGTH _ _ _ _ _ _ _ (conj Ec2 HLw1)) as [HLc1 HLc2]. cbn [FST SND fst snd] in HLc1, HLc2.
  (* the callee *)
  unfold compile_prog in Ecp. cbv zeta in Ecp.
  match type of Ecp with context [comp ?A ?B ?C ?D ?E] => destruct (comp A B C D E) as [qb [bs4 i4]] eqn:Eqb end.
  injection Ecp as Esp Efs Ebs3 Ei3. subst sp bs3 i3.
  set (sac := LENGTH args1 - k) in *.
  set (svc := MAX (wordLang.max_var prog DIV 2 + 1 - k) sac) in *.
  rewrite Efs in Hfind, Eqb.
  assert (Hsv : sac <= svc) by (unfold svc; rewrite MAX_max; lia).
  assert (Hfs2 : sac <= fs) by (rewrite <- Efs; destruct (svc =? 0) eqn:E; [apply N.eqb_eq in E|]; lia).
  assert (Hsac : stack_arg_count dest' (LENGTH args + 1) k = sac).
  { unfold sac. destruct dest as [pos|]; cbn [call_dest] in Ecd.
    - injection Ecd as <- <-. cbn in HLa1 |- *. lia.
    - destruct (LENGTH args =? 0) eqn:E0.
      + apply N.eqb_eq in E0. injection Ecd as <- <-. cbn in HLa1 |- *. lia.
      + destruct (wReg2 (LAST args) (k, (f, f'))) as [x1 r]. injection Ecd as <- <-. cbn in HLa1 |- *.
        lia. }
  assert (HLa2 : LENGTH args1 <= LENGTH args + 1) by (destruct dest; cbn in HLa1; lia).
  assert (HsF : sac <= f) by (unfold sac; lia).
  assert (Hdr : forall r, dest' = inr r -> r <> 0 /\ r <> k).
  { intros r Er. destruct dest as [pos|]; cbn [call_dest] in Ecd; [injection Ecd as _ <-; discriminate|].
    destruct (LENGTH args =? 0) eqn:E0; [injection Ecd as _ <-; discriminate|]. apply N.eqb_neq in E0.
    unfold wReg2 in Ecd. destruct (LAST args DIV 2 <? k) eqn:Ek; injection Ecd as _ <-; injection Er as <-; [|lia].
    apply N.ltb_lt in Ek. split; [|lia].
    rewrite Hargs in Ek |- *. destruct (LAST_GENLIST_evens (LENGTH args) E0) as [Hl0 Hle].
    pose proof (even_div2 _ Hle). lia. }
  assert (Hnt : (NONE : option (stackSem.result a)) <> SOME TimeOut) by discriminate.
  rewrite wordSem.fix_clock_evaluate in Hev.
  destruct h as [[hv [hc [h1 h2]]]|].
  1:{
  destruct (comp ac false hc (bs2, n2) (k, (f, f'))) as [q4 [bs3 n3]] eqn:Ec4.
  injection Hcomp as <- <- <-.
  destruct Hhcl as (-> & Hpac4 & Hflat4 & Hmax4).
  pose proof (comp_IMP_isPREFIX _ _ _ _ _ _ _ Ec4) as Hp4. cbn [FST fst] in Hp4.
  destruct (comp_IMP_LENGTH _ _ _ _ _ _ _ (conj Ec4 HLc1)) as [HLd1 HLd2]. cbn [FST SND fst snd] in HLd1, HLd2.
  destruct (evaluate_wLive ac k f f' lens live bs n q1 bs1 n1 s t4 envs) as (t5 & E5 & HP5 & H5 & HL5 & HS5 & HG5).
  { split; [exact Ewl|]. split; [intros x Hx; destruct (Hlive x (or_introl Hx)) as (? & ? & _); split; assumption|].
    split; [intros x Hx; destruct (Hlive x (or_intror Hx)) as (? & ? & _); split; assumption|].
    split; [exact H4|]. split; [lia|]. split; [exact Ecut|]. split; [exact Hbs1|]. split; [lia|].
    eapply isPREFIX_TRANS; split; [exact Hp2|]. eapply isPREFIX_TRANS; split; [exact Hp4|].
    eapply isPREFIX_TRANS; split; [exact Hpre|]. apply isPREFIX_DROP; exact Hbm4. }
  pose proof H5 as H5'. sr_destr H5'.
  pose proof (evaluate_mono _ _ _ _ E5) as [Hbm5 Hcd5]. pose proof (isPREFIX_LENGTH' _ _ Hbm5) as Hlbm5.
  cbn [StackHandlerArgs StackArgs handler_slots]. rewrite Hsac.
  (* space for the handler *)
  destruct (stack_space t5 <? 3) eqn:Eov1.
  { apply N.ltb_lt in Eov1. exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. exists (empty_env t5), (SOME (Halt (Word (n2w 2)))). split.
    - rewrite set_clock_add0, (ev_seq_none _ _ _ _ E4), (ev_seq_none _ _ _ _ E5), ev_seq, ev_seq, ev_stackalloc, Hus0.
      cbn [negb]. rewrite (proj2 (N.ltb_lt _ _) Eov1). reflexivity.
    - apply (call_ret_overflow ac k f f' s t5 lens envs (SOME (2, (hc, (h1, h2)))) args1 ss fs prog vs ret_code l1 l2 res s1 _ HP5 Hthe ltac:(cbn; lia) Hgd Hres Hev).
      unfold empty_env. stk_fields. exact Hffi0. }
  apply N.ltb_ge in Eov1.
  assert (Hlc : loc_check (code t5) (h1, h2)).
  { apply (loc_check_SUBSET _ _ (subspt_trans _ _ _ (conj Hcd4 Hcd5))), Hlab. cbn [get_labels].
    cbv [pred_set.UNION pred_set.INSERT pred_set.IN pred_set.EMPTY]. tauto. }
  destruct (evaluate_PushHandler ac k f f' s t5 lens envs 2 hc h1 h2) as (tp & Ep' & Etp & HELp & HGp & HSp & HLp & HPp).
  { split; [exact Eov1|]. split; [exact HP5|exact Hlc]. }
  assert (Htp : clock tp = clock t5 /\ code tp = code t5 /\ bitmaps tp = bitmaps t5 /\ use_stack tp = use_stack t5 /\ ffi tp = ffi t5).
  { rewrite Etp. stk_fields. repeat split. }
  destruct Htp as (Hctp & Hcodetp & Hbmtp & Hustp & Hffitp).
  destruct (stack_space tp <? sac) eqn:Eov2.
  { apply N.ltb_lt in Eov2. exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. exists (empty_env tp), (SOME (Halt (Word (n2w 2)))). split.
    - rewrite set_clock_add0, (ev_seq_none _ _ _ _ E4), (ev_seq_none _ _ _ _ E5), (ev_seq_none _ _ _ _ Ep'), ev_seq.
      rewrite (ev_stackargs _ _ _ _ ltac:(rewrite Hustp; exact Hus0)).
      rewrite (proj2 (N.ltb_lt _ _) Eov2). reflexivity.
    - apply (call_ret_overflow ac k f f' s t5 lens envs (SOME (2, (hc, (h1, h2)))) args1 ss fs prog vs ret_code l1 l2 res s1 _ HP5 Hthe ltac:(cbn; lia) Hgd Hres Hev).
      unfold empty_env. stk_fields. rewrite Hffitp. exact Hffi0. }
  apply N.ltb_ge in Eov2.
  assert (Hustp' : use_stack tp) by (rewrite Hustp; exact Hus0).
  destruct (evaluate_stack_move k sac 0 (set_stack_space (stack_space tp - sac) tp) (f + 3))
    as (T7 & E7 & S7 & R7 & ET7 & HG7 & HL7 & HS7 & HD7 & HEL7).
  { stk_fields. split; [exact Hustp'|]. split; [lia|lia]. }
  cbv zeta in HEL7. stk_fields. subst T7.
  set (T7 := set_regs R7 (set_stack S7 (set_stack_space (stack_space tp - sac) tp))) in *.
  assert (E7' : evaluate (stack_move sac 0 (f + 3) k (StackAlloc sac), tp) = (NONE, T7))
    by (rewrite (ev_stackargs _ _ _ _ Hustp'), (proj2 (N.ltb_ge _ _) Eov2); exact E7).
  assert (HR7 : forall i, i <> k -> FLOOKUP R7 i = FLOOKUP (regs tp) i).
  { intros i Hi. pose proof (HG7 i Hi) as G. unfold stackSem.get_var, T7 in G. stk_fields. exact G. }
  assert (Hfind7 : find_code dest' (regs T7 \\ 0) (code T7) = SOME (Seq (StackAlloc (fs - sac)) qb)).
  { apply (find_code_preserve dest' (regs t4) _ (code t4)); [exact Hfind|unfold T7; stk_fields; rewrite Hcodetp; exact Hcd5|].
    intros r Er. destruct (Hdr r Er) as [Hr0 Hrk]. unfold T7. stk_fields. rewrite DOMSUB_FLOOKUP_THM.
    rewrite decide_False by congruence. rewrite HR7 by exact Hrk.
    pose proof (HGp r Hrk) as G. unfold stackSem.get_var in G. rewrite G.
    pose proof (HG5 r Hrk) as G2. unfold stackSem.get_var in G2. exact G2. }
  assert (Hc7 : clock T7 = wordSem.clock s) by (unfold T7; stk_fields; congruence).
  set (CALL := Call (SOME (Seq Skip (copy_ret false true (k, (f, f')) vs (PopHandler false (k, (f, f')) q2)), (0, (l1, l2)))) dest' (SOME (q4, (h1, h2)))).
  assert (Epre : forall ck, evaluate (Seq q0 (Seq q1 (Seq (PushHandler false h1 h2 (k, (f, f'))) (Seq (stack_move sac 0 (f + 3) k (StackAlloc sac))
                    (Seq Skip CALL)))), set_clock (clock t + ck) t) =
                  evaluate (CALL, set_clock (clock T7 + ck) T7)).
  { intros ck. rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj E4 Hnt))).
    rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj E5 Hnt))).
    rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj Ep' Hnt))).
    rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj E7' Hnt))).
    rewrite (ev_seq_none _ _ _ _ (ev_skip _)). reflexivity. }
  destruct (wordSem.clock s =? 0) eqn:Ec0.
  { injection Hev as <- <-. apply N.eqb_eq in Ec0.
    exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. exists (empty_env (set_clock (clock T7 + 0) T7)), (SOME TimeOut). split.
    - rewrite Epre. unfold CALL. rewrite (ev_call_ret _ _ _ _ _ _ (set_clock (clock T7 + 0) T7) Hfind7). stk_fields.
      rewrite Hc7, Ec0. reflexivity.
    - cbn [option_map compile_result]. rewrite bd_neq_false.
      unfold wordSem.flush_state, empty_env, T7. ws_fields. stk_fields. split; [rewrite Hffitp; symmetry; exact Hffi0|lia]. }
  apply N.eqb_neq in Ec0.
  set (hnd := SOME (2, (hc, (h1, h2)))) in *.
  destruct (wordSem.evaluate (prog, wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s)))) as [r s2] eqn:Ep.
  change (wret_cont vs envs ret_code l1 l2 hnd r s2 = (res, s1)) in Hev.
  assert (Hev' : (if wordSem.clock s =? 0 then
       (SOME wordSem.TimeOut, wordSem.flush_state true
          (wordSem.set_stack_max (wordSem.stack_max (wordSem.call_env args1 ss (wordSem.push_env envs hnd s))) (wordSem.set_stack [] s)))
     else let '(r, s2) := wordSem.evaluate (prog, wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s))) in
       wret_cont vs envs ret_code l1 l2 hnd r s2) = (res, s1))
    by (rewrite (proj2 (N.eqb_neq _ _) Ec0), Ep; exact Hev).
  assert (Ecall : forall ck, evaluate (CALL, set_clock (clock T7 + ck) T7) =
                  match evaluate (Seq (StackAlloc (fs - sac)) qb, dec_clock (set_var 0 (Loc l1 l2) (set_clock (clock T7 + ck) T7))) with
                  | (SOME (Result x), s2) => if negb (bool_decide (x = Loc l1 l2)) then (SOME Error, s2)
                                             else evaluate (Seq Skip (copy_ret false true (k, (f, f')) vs (PopHandler false (k, (f, f')) q2)), s2)
                  | (SOME (Exception x), s2) => if negb (bool_decide (x = Loc h1 h2)) then (SOME Error, s2) else evaluate (q4, s2)
                  | (NONE, s) => (SOME Error, s)
                  | (SOME (Break _), s) => (SOME Error, s)
                  | (SOME (Continue _), s) => (SOME Error, s)
                  | (res, s) => (res, s)
                  end).
  { intros ck. unfold CALL. rewrite (ev_call_ret _ _ _ _ _ _ (set_clock (clock T7 + ck) T7) Hfind7). stk_fields.
    replace (clock T7 + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia). reflexivity. }
  assert (HsT7 : stack_space T7 = stack_space tp - sac) by (unfold T7; stk_fields; reflexivity).
  destruct (stack_space T7 <? fs - sac) eqn:Eov3.
  { apply N.ltb_lt in Eov3. exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. eexists. eexists. split.
    - rewrite Epre, Ecall, ev_seq, ev_stackalloc. unfold dec_clock, set_var. stk_fields.
      unfold T7 at 1. stk_fields. rewrite Hustp'. cbn [negb].
      replace (stack_space T7 <? fs - sac) with true by (symmetry; apply N.ltb_lt; exact Eov3). reflexivity.
    - apply (call_ret_overflow ac k f f' s t5 lens envs hnd args1 ss fs prog vs ret_code l1 l2 res s1 _ HP5 Hthe ltac:(cbn; lia) Hgd Hres Hev').
      unfold empty_env, dec_clock, set_var, T7. stk_fields. rewrite Hffitp. exact Hffi0. }
  apply N.ltb_ge in Eov3.
  set (T8 := set_stack_space (stack_space T7 - (fs - sac)) (dec_clock (set_var 0 (Loc l1 l2) T7))).
  assert (HT8 : state_rel ac k fs svc (wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s))) T8 (f' :: lens) 0).
  { apply (state_rel_callee ac k f' s tp lens envs hnd args1 ss fs svc sac (f + 3) S7 R7 xs l1 l2 args HPp HR7).
    - intros n0 v Hl Hkn. destruct (Hloc0 n0 v Hl) as [_ G]. rewrite (proj2 (N.ltb_lt _ _) Hkn) in G.
      pose proof (HGp (n0 DIV 2) ltac:(lia)) as G2. unfold stackSem.get_var in G2. rewrite G2. exact G.
    - intros n0 v Hl Hkn. destruct (Hloc0 n0 v Hl) as [_ G]. rewrite (proj2 (N.ltb_ge _ _) Hkn) in G.
      destruct G as [G Gk]. apply oEL_TAKE_SOME in G. rewrite N.add_0_r in G.
      pose proof (oEL_SOME_lt _ _ _ G) as Gb. rewrite LENGTH_DROP' in Gb.
      rewrite oEL_EL in G by (rewrite LENGTH_DROP'; lia).
      rewrite HELp in G by lia.
      replace (f + 3 - 1 - (n0 DIV 2 - k)) with (f - 1 - (n0 DIV 2 - k) + 3) by (clear - Hf Gk;lia). rewrite oEL_EL by (rewrite LENGTH_DROP';clear - HSp HLp Gb HL5 HS5;lia). exact G.
    - rewrite HL7. reflexivity.
    - rewrite HS7 in HD7. stk_fields. replace (stack_space tp - sac + 0 + sac) with (stack_space tp) in HD7 by lia. exact HD7.
    - intros x Hx. rewrite HS7 in HEL7. stk_fields. rewrite !N.add_0_r in HEL7.
      rewrite !oEL_EL by (rewrite LENGTH_DROP'; try rewrite <- HL7; stk_fields; lia). rewrite HEL7 by exact Hx. reflexivity.
    - lia.
    - exact Egv.
    - exact Hargs.
    - exists lx. exact Hxs.
    - reflexivity.
    - exact Hsv.
    - exact Eov2.
    - symmetry. exact Efs.
    - exact Hthe.
    - rewrite <- HsT7. exact Eov3. }
  assert (Hr : r <> SOME wordSem.Error) by (intros ->; injection Hev as <- _; congruence).
  pose proof (evaluate_mono _ _ _ _ Ep') as [Hbmp Hcdp].
  pose proof (evaluate_mono _ _ _ _ E7') as [Hbm7 Hcd7].
  assert (Hbm8 : bitmaps T8 = bitmaps T7) by reflexivity.
  assert (Hcd8 : code T8 = code T7) by reflexivity.
  destruct (IH (prog, wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s))))
    with k fs svc r s2 T8 bs0 i0 bs4 i4 qb (f' :: lens) as (ck & Paid1 & t1 & res1 & Eq1 & HRc).
  { right. cbn [snd]. unfold hnd, wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock. ws_fields.
    split; [reflexivity|]. left. lia. }
  { split; [exact Ep|]. split; [exact Hr|]. split; [exact HT8|]. split; [exact Hpac1|]. split; [exact Hflat1|].
    split; [exact Eqb|]. split; [exact Hi1|].
    pose proof (isPREFIX_LENGTH' _ _ Hbm7) as Hlbm7. pose proof (isPREFIX_LENGTH' _ _ Hbmp) as Hlbmp.
    rewrite Hbm8. split; [lia|]. split.
    - eapply isPREFIX_TRANS; split; [exact Hi3|]. apply isPREFIX_DROP.
      eapply isPREFIX_TRANS; split; [exact Hbm4|]. eapply isPREFIX_TRANS; split; [exact Hbm5|].
      eapply isPREFIX_TRANS; split; [exact Hbmp|exact Hbm7].
    - split.
      + pose proof (find_code_IMP_get_labels _ _ _ _ Hfind) as Hgl. intros z Hz. rewrite Hcd8.
        apply (loc_check_SUBSET _ _ Hcd7), (loc_check_SUBSET _ _ Hcdp), (loc_check_SUBSET _ _ Hcd5), Hgl. cbn [get_labels]. right. exact Hz.
      + unfold svc. pose proof (N.div_mod (wordLang.max_var prog) 2 ltac:(lia)) as D1.
        pose proof (N.mod_lt (wordLang.max_var prog) 2 ltac:(lia)) as D2. rewrite MAX_max. clear - D1 D2. lia. }
  assert (Ecb : forall ck', evaluate (Seq (StackAlloc (fs - sac)) qb, dec_clock (set_var 0 (Loc l1 l2) (set_clock (clock T7 + ck') T7))) =
                            evaluate (qb, set_clock (clock T8 + ck') T8)).
  { intros ck'. rewrite ev_seq, ev_stackalloc. unfold dec_clock at 1, set_var at 1. stk_fields.
    unfold T7 at 1. stk_fields. rewrite Hustp'. cbn [negb].
    replace (stack_space T7 <? fs - sac) with false by (symmetry; apply N.ltb_ge; exact Eov3).
    unfold T8. rewrite <- call_state_eq by (clear - Hc7 Ec0;lia). reflexivity. }
  assert (Hhcall : wordSem.handler (wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s))) = LENGTH (wordSem.stack s))
    by (unfold hnd, wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock; ws_fields; reflexivity).
  assert (BodyPaid : paid (ticket dest) s s2 None ck).
  { refine (enter_payment _ _ _ _ _ _ _ _ Elk Efc _ _ Ep Paid1).
    - reflexivity.
    - try unfold hnd. unfold wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock;ws_fields;clear - Ec0;lia. }
  destruct (decide (OPTION_MAP compile_result r = res1)) as [<-|Hne1].
  2:{ rewrite bd_true' in HRc by exact Hne1. destruct HRc as (-> & Hio1 & Hsl1).
      exists ck. split.
      { eapply cont_tax;[exact Hev|exact Hres|]. eapply paid_larger;[|exact BodyPaid]. cbn [ticket bill depth];clear;lia. }
      exists t1, (SOME (Halt (Word (n2w 2)))). split.
      - rewrite Epre, Ecall, Ecb, Eq1. reflexivity.
      - rewrite bd_true' by (destruct res as [r0|]; [cbn; intros E; injection E as E; apply (compile_result_NOT_2 r0 Hgd), E|discriminate]).
        destruct (wret_cont_mono _ _ _ _ _ _ _ _ _ _ Hev Hres) as [M1 M2].
        split; [reflexivity|]. split; [eapply isPREFIX_TRANS; split; [exact Hio1|exact M1]|apply M2; exact Hsl1]. }
  rewrite bd_neq_false in HRc.
  destruct r as [[x ys|x y|bn|cn| | |fe|]|]; unfold wret_cont in Hev;
    try (injection Hev as <- _; congruence);
    try (match type of Hev with (SOME ?R, _) = _ =>
           injection Hev as <- <-; exists ck; split;[eapply waive_payment;[|eapply paid_larger;[|exact BodyPaid]];[reflexivity|cbn [ticket bill depth];clear;lia]|];exists t1, (OPTION_MAP compile_result (SOME R)); split;
           [rewrite Epre, Ecall, Ecb, Eq1; reflexivity|rewrite bd_neq_false; exact HRc] end).
  - (* Result *)
    destruct (negb ⌜x = Loc l1 l2⌝ || negb (LENGTH ys =? LENGTH vs)) eqn:Ex; [injection Hev as <- _; congruence|].
    apply orb_false_iff in Ex as [Ex1 Ex2]. apply negb_false_iff in Ex1, Ex2. apply bool_decide_spec in Ex1. subst x.
    apply N.eqb_eq in Ex2.
    pose proof (stack_swap.evaluate_stack_swap prog (wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s)))) as Hsw.
    rewrite Ep in Hsw. destruct Hsw as (Hkey & Hhnd & _). rewrite Hhcall in Hhnd.
    unfold hnd, wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock in Hkey. ws_fields.
    destruct (wordSem.stack s2) as [|[m l0' el' hnd'] st] eqn:Est2; [cbn in Hkey; contradiction|].
    destruct hnd' as [hnd'|]; cbn [stack_swap.s_key_eq stack_swap.s_frame_key_eq] in Hkey; [|tauto].
    destruct Hkey as (_ & Hmf & <- & <- & <-).
    destruct (wordSem.pop_env s2) as [s3|] eqn:Epop; [|injection Hev as <- _; congruence].
    unfold wordSem.pop_env in Epop. rewrite Est2 in Epop. injection Epop as <-.
    destruct (⌜_⌝) eqn:Edom in Hev; [|injection Hev as <- _; congruence].
    set (s3 := wordSem.set_vars vs ys _) in Hev.
    cbn [option_map compile_result] in HRc. destruct HRc as [HR1 Hys].
    replace (LENGTH ys - (k - 1)) with (LENGTH vs + 1 - k) in HR1 by (clear - Ex2 Hk;lia).
    pose proof HR1 as HS1. sr_destr HS1. rewrite Est2 in Hsr1.
    pose proof (stack_rel_cons_LEN_SOME _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsr1) as HLEN. rewrite !LENGTH_DROP' in HLEN.
    destruct (evaluate_copy_ret_aux k (f + 3) (LENGTH vs + 1 - k) t1) as (t' & Ecr & S' & R' & Et' & HLS' & HSS' & HDS' & HG' & Hkeep & Hcp).
    { split; [exact Hus1|]. clear - Hf HLEN Hk Hf'0; split; lia. }
    cbv zeta in Hcp. subst t'. stk_fields.
    set (T9 := set_stack_space (stack_space t1 + (LENGTH vs + 1 - k) + 3)
       (set_store Handler (EL (stack_space t1 + (LENGTH vs + 1 - k) + 2) S')
          (set_var k (EL (stack_space t1 + (LENGTH vs + 1 - k) + 2) S')
             (set_stack_space (stack_space t1 + (LENGTH vs + 1 - k)) (set_regs R' (set_stack S' t1)))))).
    assert (HT9 : state_rel ac k f f' s3 T9 lens 0).
    { apply (state_rel_return_SOME ac k f f' s2 t1 lens _ _ el' _ h1 h2 st ys vs R' S' HR1 Hys Est2 Ex2 Hvs ltac:(clear - Hlv Hla Hf;lia) Hf'0 Hf).
      - intros n0 Hn0. destruct (Hlive n0 (cut_envs_frame_dom _ _ _ _ _ _ Ecut (eq_sym Hmf) Hn0)) as (? & ? & _). split; assumption.
      - exact HLS'.
      - exact HDS'.
      - intros i Hi. pose proof (HG' i Hi) as G. unfold stackSem.get_var in G. stk_fields. exact G.
      - exact Hkeep.
      - exact Hcp. }
    pose proof (evaluate_mono _ _ _ _ Eq1) as [Hbmq Hcdq]. stk_fields.
    pose proof (wordSem.evaluate_clock _ _ _ _ Ep) as [Hck2 Htd2].
    assert (Hcd9 : is_true (subspt (code t) (code T9))).
    { unfold T9. stk_fields. rewrite <- Hcodetp in Hcd5.
      apply (subspt_trans _ _ _ (conj Hcd4 (subspt_trans _ _ _ (conj Hcd5 (subspt_trans _ _ _ (conj Hcd7 Hcdq)))))). }
    assert (Hbm9 : is_true (isPREFIX (bitmaps t) (bitmaps T9))).
    { unfold T9. stk_fields. eapply isPREFIX_TRANS; split; [exact Hbm4|]. eapply isPREFIX_TRANS; split; [exact Hbm5|].
      eapply isPREFIX_TRANS; split; [exact Hbmp|]. eapply isPREFIX_TRANS; split; [exact Hbm7|exact Hbmq]. }
    destruct (IH (ret_code, s3)) with k f f' res s1 T9 bs1 n1 bs2 n2 q2 lens as (ck' & Paid2 & t2 & res2 & Eq2 & HR2).
    { right. cbn [snd]. unfold s3, wordSem.set_vars. ws_fields.
      unfold hnd, wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock in Hck2, Htd2. ws_fields.
      split; [exact Htd2|]. left. (clear - Hck2 Ec0;lia). }
    { split; [exact Hev|]. split; [exact Hres|]. split; [exact HT9|]. split; [exact Hpac2|]. split; [exact Hflat2|].
      split; [exact Ec2|]. split; [exact HLw1|]. pose proof (isPREFIX_LENGTH' _ _ Hbm9) as Hlbm9. split; [(clear - HLw2 Hlbm9 Hbs2;lia)|].
      split; [rewrite <- HLw2; eapply isPREFIX_TRANS; split; [exact Hp4|]; eapply isPREFIX_TRANS; split; [exact Hpre|apply isPREFIX_DROP; exact Hbm9]|].
      split; [|exact Hmax2].
      intros z Hz. apply (loc_check_SUBSET _ _ Hcd9), Hlab.
      assert (Hz2 : get_labels (copy_ret false true (k, (f, f')) vs (PopHandler false (k, (f, f')) q2)) z)
        by (rewrite get_labels_copy_ret; unfold PopHandler; cbn [get_labels]; cbv [pred_set.UNION pred_set.INSERT pred_set.IN pred_set.EMPTY] in *; tauto).
      cbn [get_labels] in Hz2 |- *. cbv [pred_set.UNION pred_set.INSERT pred_set.IN pred_set.EMPTY] in *. tauto. }
    exists (ck + ck'). split.
    { eapply after_payment; [exact Hev|exact BodyPaid|exact Paid2|cbn [bill depth];clear;lia]. }
    exists t2, res2. split.
    + rewrite Epre, Ecall, Ecb.
      assert (HnT1 : SOME (Result (Loc l1 l2 : word_loc a)) <> SOME TimeOut) by discriminate.
      pose proof (evaluate_add_clock ck' _ _ _ _ (conj Eq1 HnT1)) as Ea. stk_fields.
      rewrite set_clock_set_clock, <- N.add_assoc in Ea. rewrite Ea. cbn [option_map compile_result]. cbv iota beta.
      rewrite bool_decide_eq_true_2 by reflexivity. cbn [negb].
      rewrite (ev_seq_none _ _ _ _ (ev_skip _)), (evaluate_copy_ret_Seq' true k f f' vs (PopHandler false (k, (f, f')) q2)).
      cbv zeta. unfold num_stack_ret.
      rewrite ev_seq, evaluate_copy_ret_aux_clock, Ecr. cbn [PAIR_MAP I FST SND fst snd]. cbv iota beta.
      rewrite evaluate_SeqStackFree by (stk_fields; split; [exact Hus1|(clear - HLEN HLS' Hf;lia)]).
      rewrite ev_seq, ev_stackfree. stk_fields. rewrite Hus1. cbn [negb].
      replace (LENGTH S' <? stack_space t1 + (LENGTH vs + 1 - k)) with false by (symmetry; apply N.ltb_ge; (clear - HLEN HLS' Hf;lia)).
      cbv iota beta. unfold PopHandler. cbn [handler_slots].
      rewrite ev_pophandler_q by (stk_fields; first [exact Hus1|exact Hust1|(clear - HLEN HLS' Hf;lia)]).
      exact Eq2.
    + assert (Hh3 : wordSem.handler s3 = wordSem.handler s) by (unfold s3, wordSem.set_vars; ws_fields; reflexivity).
      rewrite Hh3 in HR2. exact HR2.
  - (* Exception *)
    unfold hnd in Hev. cbv iota beta in Hev.
    destruct (negb ⌜x = Loc h1 h2⌝) eqn:Ex; [injection Hev as <- _; congruence|].
    apply negb_false_iff, bool_decide_spec in Ex. subst x.
    destruct (⌜_⌝) eqn:Edom in Hev; [|injection Hev as <- _; congruence].
    cbn [option_map compile_result] in HRc. destruct HRc as (l0 & l & HR0 & HRl & HRy).
    rewrite Hhcall, <- (state_rel_IMP_LENGTH _ _ _ _ _ _ _ _ H) in HR0.
    rewrite LASTN_MORE in HR0 by (rewrite LENGTH_cons'; lia).
    pose proof (stack_swap.evaluate_stack_swap prog (wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s)))) as Hsw.
    rewrite Ep in Hsw. destruct Hsw as (_ & e0 & e & nn & ls & m & lss & Hlast & _ & (Hmf & Hloc2) & _ & Hhnd & _).
    rewrite Hhcall in Hlast. unfold hnd, wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock in Hlast.
    ws_fields. rewrite LASTN_MORE in Hlast by (rewrite LENGTH_cons'; lia).
    injection Hlast as Em Ee0 Ee Enn Els. subst e0 e nn. cbn in Hhnd.
    assert (HT1 : state_rel ac k f f' (wordSem.set_var 2 y s2) t1 lens 0).
    { apply (state_rel_exc_handler ac k f f' s2 t1 lens l0 l y HR0 HRl HRy Hf'0 Hf).
      intros n0 Hn0. rewrite Hloc2 in Hn0.
      destruct (Hlive n0 (cut_envs_frame_dom _ _ _ _ _ _ Ecut (eq_sym Hmf) Hn0)) as (? & ? & _). split; assumption. }
    pose proof (evaluate_mono _ _ _ _ Eq1) as [Hbmq Hcdq]. stk_fields.
    pose proof (wordSem.evaluate_clock _ _ _ _ Ep) as [Hck2 Htd2].
    assert (Hcd1 : is_true (subspt (code t) (code t1))).
    { rewrite <- Hcodetp in Hcd5.
      apply (subspt_trans _ _ _ (conj Hcd4 (subspt_trans _ _ _ (conj Hcd5 (subspt_trans _ _ _ (conj Hcd7 Hcdq)))))). }
    assert (Hbm1' : is_true (isPREFIX (bitmaps t) (bitmaps t1))).
    { eapply isPREFIX_TRANS; split; [exact Hbm4|]. eapply isPREFIX_TRANS; split; [exact Hbm5|].
      eapply isPREFIX_TRANS; split; [exact Hbmp|]. eapply isPREFIX_TRANS; split; [exact Hbm7|exact Hbmq]. }
    destruct (IH (hc, wordSem.set_var 2 y s2)) with k f f' res s1 t1 bs2 n2 bs3 n3 q4 lens as (ck' & Paid2 & t2 & res2 & Eq2 & HR2).
    { right. cbn [snd]. unfold wordSem.set_var. ws_fields.
      unfold hnd, wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock in Hck2, Htd2. ws_fields.
      split; [exact Htd2|]. left. (clear - Hck2 Ec0;lia). }
    { split; [exact Hev|]. split; [exact Hres|]. split; [exact HT1|]. split; [exact Hpac4|]. split; [exact Hflat4|].
      split; [exact Ec4|]. split; [exact HLc1|]. pose proof (isPREFIX_LENGTH' _ _ Hbm1') as Hlbm1. split; [clear - HLc2 HLw2 Hlbm1 Hbs2;lia|].
      split; [rewrite <- HLc2, <- HLw2; eapply isPREFIX_TRANS; split; [exact Hpre|apply isPREFIX_DROP; exact Hbm1']|].
      split; [|exact Hmax4].
      intros z Hz. apply (loc_check_SUBSET _ _ Hcd1), Hlab.
      cbn [get_labels]. cbv [pred_set.UNION pred_set.INSERT pred_set.IN pred_set.EMPTY] in *. tauto. }
    exists (ck + ck'). split.
    { eapply after_payment; [exact Hev|exact BodyPaid|exact Paid2|]. unfold hnd. cbn [bill depth]. split;[apply N.add_le_mono_l|];apply N.le_max_r. }
    exists t2, res2. split.
    + rewrite Epre, Ecall, Ecb.
      assert (HnT1 : SOME (Exception (Loc h1 h2 : word_loc a)) <> SOME TimeOut) by discriminate.
      pose proof (evaluate_add_clock ck' _ _ _ _ (conj Eq1 HnT1)) as Ea. stk_fields.
      rewrite set_clock_set_clock, <- N.add_assoc in Ea. rewrite Ea. cbn [option_map compile_result]. cbv iota beta.
      rewrite bool_decide_eq_true_2 by reflexivity. cbn [negb]. exact Eq2.
    + assert (Hh3 : wordSem.handler (wordSem.set_var 2 y s2) = wordSem.handler s) by (unfold wordSem.set_var; ws_fields; exact Hhnd).
      rewrite Hh3 in HR2. exact HR2.
  }
  injection Hcomp as <- <- <-.
  destruct (evaluate_wLive ac k f f' lens live bs n q1 bs1 n1 s t4 envs) as (t5 & E5 & HP5 & H5 & HL5 & HS5 & HG5).
  { split; [exact Ewl|]. split; [intros x Hx; destruct (Hlive x (or_introl Hx)) as (? & ? & _); split; assumption|].
    split; [intros x Hx; destruct (Hlive x (or_intror Hx)) as (? & ? & _); split; assumption|].
    split; [exact H4|]. split; [lia|]. split; [exact Ecut|]. split; [exact Hbs1|]. split; [lia|].
    eapply isPREFIX_TRANS; split; [exact Hp2|]. eapply isPREFIX_TRANS; split; [exact Hpre|]. apply isPREFIX_DROP; exact Hbm4. }
  pose proof H5 as H5'. sr_destr H5'.
  pose proof (evaluate_mono _ _ _ _ E5) as [Hbm5 Hcd5]. pose proof (isPREFIX_LENGTH' _ _ Hbm5) as Hlbm5.
  cbn [StackArgs]. rewrite Hsac.
  destruct (stack_space t5 <? sac) eqn:Eov2.
  { apply N.ltb_lt in Eov2. exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. exists (empty_env t5), (SOME (Halt (Word (n2w 2)))). split.
    - rewrite set_clock_add0, (ev_seq_none _ _ _ _ E4), (ev_seq_none _ _ _ _ E5), ev_seq, (ev_stackargs _ _ _ _ Hus0).
      rewrite (proj2 (N.ltb_lt _ _) Eov2). reflexivity.
    - apply (call_ret_overflow ac k f f' s t5 lens envs NONE args1 ss fs prog vs ret_code l1 l2 res s1 _ HP5 Hthe ltac:(cbn; lia) Hgd Hres Hev).
      unfold empty_env. stk_fields. exact Hffi0. }
  apply N.ltb_ge in Eov2.
  destruct (evaluate_stack_move k sac 0 (set_stack_space (stack_space t5 - sac) t5) f)
    as (T7 & E7 & S7 & R7 & ET7 & HG7 & HL7 & HS7 & HD7 & HEL7).
  { stk_fields. split; [exact Hus0|]. split; [lia|exact HsF]. }
  cbv zeta in HEL7. stk_fields. subst T7.
  set (T7 := set_regs R7 (set_stack S7 (set_stack_space (stack_space t5 - sac) t5))) in *.
  assert (E7' : evaluate (stack_move sac 0 f k (StackAlloc sac), t5) = (NONE, T7))
    by (rewrite (ev_stackargs _ _ _ _ Hus0), (proj2 (N.ltb_ge _ _) Eov2); exact E7).
  assert (HR7 : forall i, i <> k -> FLOOKUP R7 i = FLOOKUP (regs t5) i).
  { intros i Hi. pose proof (HG7 i Hi) as G. unfold stackSem.get_var, T7 in G. stk_fields. exact G. }
  assert (Hfind7 : find_code dest' (regs T7 \\ 0) (code T7) = SOME (Seq (StackAlloc (fs - sac)) qb)).
  { apply (find_code_preserve dest' (regs t4) _ (code t4)); [exact Hfind|unfold T7; stk_fields; exact Hcd5|].
    intros r Er. destruct (Hdr r Er) as [Hr0 Hrk]. unfold T7. stk_fields. rewrite DOMSUB_FLOOKUP_THM.
    rewrite decide_False by congruence. rewrite HR7 by exact Hrk.
    pose proof (HG5 r Hrk) as G. unfold stackSem.get_var in G. exact G. }
  assert (Hc7 : clock T7 = wordSem.clock s) by (unfold T7; stk_fields; congruence).
  assert (Epre : forall ck, evaluate (Seq q0 (Seq q1 (Seq (stack_move sac 0 f k (StackAlloc sac))
                    (Seq Skip (Call (SOME (Seq Skip (copy_ret false false (k, (f, f')) vs q2), (0, (l1, l2)))) dest' NONE)))),
                    set_clock (clock t + ck) t) =
                  evaluate (Call (SOME (Seq Skip (copy_ret false false (k, (f, f')) vs q2), (0, (l1, l2)))) dest' NONE,
                    set_clock (clock T7 + ck) T7)).
  { intros ck. rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj E4 Hnt))).
    rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj E5 Hnt))).
    rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj E7' Hnt))).
    rewrite (ev_seq_none _ _ _ _ (ev_skip _)). reflexivity. }
  destruct (wordSem.clock s =? 0) eqn:Ec0.
  { injection Hev as <- <-. apply N.eqb_eq in Ec0.
    exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. exists (empty_env (set_clock (clock T7 + 0) T7)), (SOME TimeOut). split.
    - rewrite Epre, (ev_call_ret _ _ _ _ _ _ (set_clock (clock T7 + 0) T7) Hfind7). stk_fields.
      rewrite Hc7, Ec0. reflexivity.
    - cbn [option_map compile_result]. rewrite bd_neq_false.
      unfold wordSem.flush_state, empty_env, T7. ws_fields. stk_fields. split; [symmetry; exact Hffi0|lia]. }
  apply N.eqb_neq in Ec0.
  destruct (wordSem.evaluate (prog, wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s)))) as [r s2] eqn:Ep.
  change (wret_cont vs envs ret_code l1 l2 NONE r s2 = (res, s1)) in Hev.
  assert (Hev' : (if wordSem.clock s =? 0 then
       (SOME wordSem.TimeOut, wordSem.flush_state true
          (wordSem.set_stack_max (wordSem.stack_max (wordSem.call_env args1 ss (wordSem.push_env envs NONE s))) (wordSem.set_stack [] s)))
     else let '(r, s2) := wordSem.evaluate (prog, wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s))) in
       wret_cont vs envs ret_code l1 l2 NONE r s2) = (res, s1))
    by (rewrite (proj2 (N.eqb_neq _ _) Ec0), Ep; exact Hev).
  assert (Ecall : forall ck, evaluate (Call (SOME (Seq Skip (copy_ret false false (k, (f, f')) vs q2), (0, (l1, l2)))) dest' NONE,
                    set_clock (clock T7 + ck) T7) =
                  match evaluate (Seq (StackAlloc (fs - sac)) qb, dec_clock (set_var 0 (Loc l1 l2) (set_clock (clock T7 + ck) T7))) with
                  | (SOME (Result x), s2) => if negb (bool_decide (x = Loc l1 l2)) then (SOME Error, s2)
                                             else evaluate (Seq Skip (copy_ret false false (k, (f, f')) vs q2), s2)
                  | (SOME (Exception x), s2) => (SOME (Exception x), s2)
                  | (NONE, s) => (SOME Error, s)
                  | (SOME (Break _), s) => (SOME Error, s)
                  | (SOME (Continue _), s) => (SOME Error, s)
                  | (res, s) => (res, s)
                  end).
  { intros ck. rewrite (ev_call_ret _ _ _ _ _ _ (set_clock (clock T7 + ck) T7) Hfind7). stk_fields.
    replace (clock T7 + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia). reflexivity. }
  assert (HsT7 : stack_space T7 = stack_space t5 - sac) by (unfold T7; stk_fields; reflexivity).
  destruct (stack_space T7 <? fs - sac) eqn:Eov3.
  { apply N.ltb_lt in Eov3. exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. eexists. eexists. split.
    - rewrite Epre, Ecall, ev_seq, ev_stackalloc. unfold dec_clock, set_var. stk_fields.
      unfold T7 at 1. stk_fields. rewrite Hus0. cbn [negb].
      replace (stack_space T7 <? fs - sac) with true by (symmetry; apply N.ltb_lt; exact Eov3). reflexivity.
    - apply (call_ret_overflow ac k f f' s t5 lens envs NONE args1 ss fs prog vs ret_code l1 l2 res s1 _ HP5 Hthe ltac:(cbn; lia) Hgd Hres Hev').
      unfold empty_env, dec_clock, set_var, T7. stk_fields. exact Hffi0. }
  apply N.ltb_ge in Eov3.
  set (T8 := set_stack_space (stack_space T7 - (fs - sac)) (dec_clock (set_var 0 (Loc l1 l2) T7))).
  assert (HT8 : state_rel ac k fs svc (wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s))) T8 (f' :: lens) 0).
  { apply (state_rel_callee ac k f' s t5 lens envs NONE args1 ss fs svc sac f S7 R7 xs l1 l2 args HP5 HR7).
    - intros n0 v Hl Hkn. destruct (Hloc0 n0 v Hl) as [_ G]. rewrite (proj2 (N.ltb_lt _ _) Hkn) in G. exact G.
    - intros n0 v Hl Hkn. destruct (Hloc0 n0 v Hl) as [_ G]. rewrite (proj2 (N.ltb_ge _ _) Hkn) in G.
      destruct G as [G _]. apply oEL_TAKE_SOME in G. rewrite N.add_0_r in G. exact G.
    - rewrite HL7. reflexivity.
    - rewrite HS7 in HD7. stk_fields. replace (stack_space t5 - sac + 0 + sac) with (stack_space t5) in HD7 by lia. exact HD7.
    - intros x Hx. rewrite HS7 in HEL7. stk_fields. rewrite !N.add_0_r in HEL7.
      rewrite !oEL_EL by (rewrite LENGTH_DROP'; try rewrite <- HL7; stk_fields; lia). rewrite HEL7 by exact Hx. reflexivity.
    - exact HsF.
    - exact Egv.
    - exact Hargs.
    - exists lx. exact Hxs.
    - reflexivity.
    - exact Hsv.
    - exact Eov2.
    - symmetry. exact Efs.
    - exact Hthe.
    - rewrite <- HsT7. exact Eov3. }
  assert (Hr : r <> SOME wordSem.Error) by (intros ->; injection Hev as <- _; congruence).
  pose proof (evaluate_mono _ _ _ _ E7') as [Hbm7 Hcd7].
  assert (Hbm8 : bitmaps T8 = bitmaps T7) by reflexivity.
  assert (Hcd8 : code T8 = code T7) by reflexivity.
  destruct (IH (prog, wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s))))
    with k fs svc r s2 T8 bs0 i0 bs4 i4 qb (f' :: lens) as (ck & Paid1 & t1 & res1 & Eq1 & HRc).
  { right. cbn [snd]. unfold wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock. ws_fields.
    split; [reflexivity|]. left. lia. }
  { split; [exact Ep|]. split; [exact Hr|]. split; [exact HT8|]. split; [exact Hpac1|]. split; [exact Hflat1|].
    split; [exact Eqb|]. split; [exact Hi1|].
    pose proof (isPREFIX_LENGTH' _ _ Hbm7) as Hlbm7.
    rewrite Hbm8. split; [lia|]. split.
    - eapply isPREFIX_TRANS; split; [exact Hi3|]. apply isPREFIX_DROP.
      eapply isPREFIX_TRANS; split; [exact Hbm4|]. eapply isPREFIX_TRANS; split; [exact Hbm5|exact Hbm7].
    - split.
      + pose proof (find_code_IMP_get_labels _ _ _ _ Hfind) as Hgl. intros z Hz. rewrite Hcd8.
        apply (loc_check_SUBSET _ _ Hcd7), (loc_check_SUBSET _ _ Hcd5), Hgl. cbn [get_labels]. right. exact Hz.
      + unfold svc. pose proof (N.div_mod (wordLang.max_var prog) 2 ltac:(lia)) as D1.
        pose proof (N.mod_lt (wordLang.max_var prog) 2 ltac:(lia)) as D2. rewrite MAX_max. clear - D1 D2. lia. }
  assert (Ecb : forall ck', evaluate (Seq (StackAlloc (fs - sac)) qb, dec_clock (set_var 0 (Loc l1 l2) (set_clock (clock T7 + ck') T7))) =
                            evaluate (qb, set_clock (clock T8 + ck') T8)).
  { intros ck'. rewrite ev_seq, ev_stackalloc. unfold dec_clock at 1, set_var at 1. stk_fields.
    unfold T7 at 1. stk_fields. rewrite Hus0. cbn [negb].
    replace (stack_space T7 <? fs - sac) with false by (symmetry; apply N.ltb_ge; exact Eov3).
    unfold T8. rewrite <- call_state_eq by (clear - Hc7 Ec0;lia). reflexivity. }
  assert (Hhcall : wordSem.handler (wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s))) = wordSem.handler s)
    by (unfold wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock; ws_fields; reflexivity).
  assert (BodyPaid : paid (ticket dest) s s2 None ck).
  { refine (enter_payment _ _ _ _ _ _ _ _ Elk Efc _ _ Ep Paid1).
    - reflexivity.
    - try unfold hnd. unfold wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock;ws_fields;clear - Ec0;lia. }
  destruct (decide (OPTION_MAP compile_result r = res1)) as [<-|Hne1].
  2:{ rewrite bd_true' in HRc by exact Hne1. destruct HRc as (-> & Hio1 & Hsl1).
      exists ck. split.
      { eapply cont_tax;[exact Hev|exact Hres|]. eapply paid_larger;[|exact BodyPaid]. cbn [ticket bill depth];clear;lia. }
      exists t1, (SOME (Halt (Word (n2w 2)))). split.
      - rewrite Epre, Ecall, Ecb, Eq1. reflexivity.
      - rewrite bd_true' by (destruct res as [r0|]; [cbn; intros E; injection E as E; apply (compile_result_NOT_2 r0 Hgd), E|discriminate]).
        destruct (wret_cont_mono _ _ _ _ _ _ _ _ _ _ Hev Hres) as [M1 M2].
        split; [reflexivity|]. split; [eapply isPREFIX_TRANS; split; [exact Hio1|exact M1]|apply M2; exact Hsl1]. }
  rewrite bd_neq_false in HRc.
  destruct r as [[x ys|x y|bn|cn| | |fe|]|]; unfold wret_cont in Hev;
    try (injection Hev as <- _; congruence);
    try (match type of Hev with (SOME ?R, _) = _ =>
           injection Hev as <- <-; exists ck; split;[eapply waive_payment;[|eapply paid_larger;[|exact BodyPaid]];[reflexivity|cbn [ticket bill depth];clear;lia]|];exists t1, (OPTION_MAP compile_result (SOME R)); split;
           [rewrite Epre, Ecall, Ecb, Eq1; reflexivity|rewrite bd_neq_false; exact HRc] end).
  - (* Result *)
    destruct (negb ⌜x = Loc l1 l2⌝ || negb (LENGTH ys =? LENGTH vs)) eqn:Ex; [injection Hev as <- _; congruence|].
    apply orb_false_iff in Ex as [Ex1 Ex2]. apply negb_false_iff in Ex1, Ex2. apply bool_decide_spec in Ex1. subst x.
    apply N.eqb_eq in Ex2.
    pose proof (stack_swap.evaluate_stack_swap prog (wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s)))) as Hsw.
    rewrite Ep in Hsw. destruct Hsw as (Hkey & Hhnd & _). rewrite Hhcall in Hhnd.
    unfold wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock in Hkey. ws_fields.
    destruct (wordSem.stack s2) as [|[m l0' el' hnd'] st] eqn:Est2; [cbn in Hkey; contradiction|].
    destruct hnd' as [hnd'|]; cbn [stack_swap.s_key_eq stack_swap.s_frame_key_eq] in Hkey; [tauto|].
    destruct Hkey as (_ & Hmf & <- & <-).
    destruct (wordSem.pop_env s2) as [s3|] eqn:Epop; [|injection Hev as <- _; congruence].
    unfold wordSem.pop_env in Epop. rewrite Est2 in Epop. injection Epop as <-.
    destruct (⌜_⌝) eqn:Edom in Hev; [|injection Hev as <- _; congruence].
    set (s3 := wordSem.set_vars vs ys _) in Hev.
    cbn [option_map compile_result] in HRc. destruct HRc as [HR1 Hys].
    replace (LENGTH ys - (k - 1)) with (LENGTH vs + 1 - k) in HR1 by (clear - Ex2 Hk;lia).
    pose proof HR1 as HS1. sr_destr HS1. rewrite Est2 in Hsr1.
    pose proof (stack_rel_cons_LEN_NONE _ _ _ _ _ _ _ _ _ _ _ _ Hsr1) as HLEN. rewrite !LENGTH_DROP' in HLEN.
    destruct (evaluate_copy_ret_aux k f (LENGTH vs + 1 - k) t1) as (t' & Ecr & S' & R' & Et' & HLS' & HSS' & HDS' & HG' & Hkeep & Hcp).
    { split; [exact Hus1|]. split; [(clear - Hf HLEN Hk Hf'0;lia)|(clear - Hf HLEN Hk Hf'0;lia)]. }
    cbv zeta in Hcp. subst t'. stk_fields.
    set (T9 := set_stack_space (stack_space t1 + (LENGTH vs + 1 - k)) (set_regs R' (set_stack S' t1))).
    assert (HT9 : state_rel ac k f f' s3 T9 lens 0).
    { apply (state_rel_return_NONE ac k f f' s2 t1 lens _ _ el' st ys vs R' S' HR1 Hys Est2 Ex2 Hvs ltac:((clear - Hlv Hf Hla;lia)) Hf'0 Hf).
      - intros n0 Hn0. destruct (Hlive n0 (cut_envs_frame_dom _ _ _ _ _ _ Ecut (eq_sym Hmf) Hn0)) as (? & ? & _). split; assumption.
      - exact HLS'.
      - exact HDS'.
      - intros i Hi. pose proof (HG' i Hi) as G. unfold stackSem.get_var in G. stk_fields. exact G.
      - exact Hkeep.
      - exact Hcp. }
    pose proof (evaluate_mono _ _ _ _ Eq1) as [Hbmq Hcdq]. stk_fields.
    pose proof (wordSem.evaluate_clock _ _ _ _ Ep) as [Hck2 Htd2].
    assert (Hcd9 : is_true (subspt (code t) (code T9))).
    { unfold T9. stk_fields. apply (subspt_trans _ _ _ (conj Hcd4 (subspt_trans _ _ _ (conj Hcd5 (subspt_trans _ _ _ (conj Hcd7 Hcdq)))))). }
    assert (Hbm9 : is_true (isPREFIX (bitmaps t) (bitmaps T9))).
    { unfold T9. stk_fields. eapply isPREFIX_TRANS; split; [exact Hbm4|]. eapply isPREFIX_TRANS; split; [exact Hbm5|].
      eapply isPREFIX_TRANS; split; [exact Hbm7|exact Hbmq]. }
    destruct (IH (ret_code, s3)) with k f f' res s1 T9 bs1 n1 bs2 n2 q2 lens as (ck' & Paid2 & t2 & res2 & Eq2 & HR2).
    { right. cbn [snd]. unfold s3, wordSem.set_vars. ws_fields.
      unfold wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock in Hck2, Htd2. ws_fields.
      split; [exact Htd2|]. left. (clear - Hck2 Ec0;lia). }
    { split; [exact Hev|]. split; [exact Hres|]. split; [exact HT9|]. split; [exact Hpac2|]. split; [exact Hflat2|].
      split; [exact Ec2|]. split; [exact HLw1|]. pose proof (isPREFIX_LENGTH' _ _ Hbm9) as Hlbm9. split; [(clear - HLw2 Hlbm9 Hbs2;lia)|].
      split; [rewrite <- HLw2; eapply isPREFIX_TRANS; split; [exact Hpre|apply isPREFIX_DROP; exact Hbm9]|].
      split; [|exact Hmax2].
      intros z Hz. apply (loc_check_SUBSET _ _ Hcd9), Hlab.
      assert (Hz2 : get_labels (if num_stack_ret k vs =? 0 then q2 else Seq (copy_ret_aux k f (num_stack_ret k vs)) (SeqStackFree (num_stack_ret k vs) q2)) z)
        by (change (get_labels (copy_ret false false (k, (f, f')) vs q2) z); rewrite get_labels_copy_ret; exact Hz).
      cbn [get_labels]. cbv [pred_set.UNION pred_set.INSERT pred_set.IN pred_set.EMPTY] in *. tauto. }
    exists (ck + ck'). split.
    { eapply after_payment; [exact Hev|exact BodyPaid|exact Paid2|cbn [bill depth];clear;lia]. }
    exists t2, res2. split.
    + rewrite Epre, Ecall, Ecb.
      assert (HnT1 : SOME (Result (Loc l1 l2 : word_loc a)) <> SOME TimeOut) by discriminate.
      pose proof (evaluate_add_clock ck' _ _ _ _ (conj Eq1 HnT1)) as Ea. stk_fields.
      rewrite set_clock_set_clock, <- N.add_assoc in Ea. rewrite Ea. cbn [option_map compile_result]. cbv iota beta.
      rewrite bool_decide_eq_true_2 by reflexivity. cbn [negb].
      rewrite (ev_seq_none _ _ _ _ (ev_skip _)), evaluate_copy_ret_Seq'. cbv zeta. unfold num_stack_ret.
      rewrite ev_seq, evaluate_copy_ret_aux_clock, Ecr. cbn [PAIR_MAP I FST SND fst snd]. cbv iota beta.
      rewrite evaluate_SeqStackFree by (stk_fields; split; [exact Hus1|(clear - HLEN HLS' Hf;lia)]).
      rewrite ev_seq, ev_stackfree. stk_fields. rewrite Hus1. cbn [negb].
      replace (LENGTH S' <? stack_space t1 + (LENGTH vs + 1 - k)) with false by (symmetry; apply N.ltb_ge; (clear - HLEN HLS' Hf;lia)).
      cbv iota beta. exact Eq2.
    + assert (Hh3 : wordSem.handler s3 = wordSem.handler s).
      { unfold s3, wordSem.set_vars. ws_fields. rewrite Hhnd. reflexivity. }
      rewrite Hh3 in HR2. exact HR2.
  - (* Exception *)
    injection Hev as <- <-. exists ck. split;[eapply waive_payment;[|eapply paid_larger;[|exact BodyPaid]];[reflexivity|cbn [ticket bill depth];clear;lia]|]. exists t1, (SOME (Exception x)). split; [rewrite Epre, Ecall, Ecb, Eq1; reflexivity|].
    cbn [option_map compile_result]. rewrite bd_neq_false. destruct HRc as (l0 & l & HR0 & HR1 & HR2).
    exists l0, l. split; [|split; [exact HR1|exact HR2]].
    rewrite Hhcall in HR0.
    assert (Hhl : wordSem.handler s + 1 <= LENGTH lens).
    { pose proof (stack_swap.evaluate_stack_swap prog (wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s)))) as Hsw.
      rewrite Ep in Hsw. destruct Hsw as (Hlt & e0 & e & nn & ls & m & lss & Hlast & _).
      rewrite Hhcall in Hlt, Hlast. unfold wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock in Hlt, Hlast.
      ws_fields. rewrite LENGTH_cons' in Hlt. rewrite (state_rel_IMP_LENGTH _ _ _ _ _ _ _ _ H).
      destruct (decide (wordSem.handler s = LENGTH (wordSem.stack s))) as [E|E]; [|lia].
      rewrite E in Hlast. rewrite LASTN_MORE in Hlast by (rewrite LENGTH_cons'; lia). discriminate. }
    rewrite LASTN_cons_lt in HR0 by lia. exact HR0.
Qed.

End CallRet.

Section CallCase.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t).

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "Call" *)
Lemma comp_correct_Call ac ret dest args h s :
  (forall y, wordSem.eval_lt y (wordLang.Call ret dest args h, s) -> comp_goal ac y) ->
  comp_goal ac (wordLang.Call ret dest args h, s).
Proof.
  intros IH. destruct ret as [[vs [live [rc [l1 l2]]]]|].
  - apply comp_correct_Call_returning. exact IH.
  - apply comp_correct_Call_tail. exact IH.
Qed.

(** Galette-only: [comp_goal] holds everywhere, by well-founded induction
    on [wordSem.eval_lt] (HOL uses [evaluate_ind]). *)
Lemma comp_goal_all ac (x : wordLang.prog a * wordSem.state a (N * c) ffi_t) : comp_goal ac x.
Proof.
  induction x as [[p s] IH] using (well_founded_induction wordSem.eval_lt_wf).
  destruct p.
  - apply comp_correct_Skip.
  - apply comp_correct_Move.
  - apply comp_correct_Inst.
  - apply comp_correct_Assign.
  - apply comp_correct_Get.
  - apply comp_correct_Set.
  - apply comp_correct_Store.
  - apply comp_correct_MustTerminate.
  - apply comp_correct_Call. exact IH.
  - apply comp_correct_Seq. exact IH.
  - apply comp_correct_If. exact IH.
  - apply comp_correct_Loop. exact IH.
  - apply comp_correct_Alloc.
  - apply comp_correct_StoreConsts.
  - apply comp_correct_Raise.
  - apply comp_correct_Return.
  - apply comp_correct_Break.
  - apply comp_correct_Continue.
  - apply comp_correct_Tick.
  - apply comp_correct_OpCurrHeap.
  - apply comp_correct_LocValue.
  - apply comp_correct_Install.
  - apply comp_correct_CodeBufferWrite.
  - apply comp_correct_DataBufferWrite.
  - apply comp_correct_FFI.
  - apply comp_correct_ShareInst.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 *)
Theorem comp_correct : forall ac (prog : wordLang.prog a) (s : wordSem.state a (N * c) ffi_t)
    k f f' res s1 (t : stackSem.state a c ffi_t) bs n bs' n' sprog lens,
  wordSem.evaluate (prog, s) = (res, s1) /\ res <> SOME wordSem.Error /\
  state_rel ac k f f' s t lens 0 /\
  post_alloc_conventions k prog /\
  flat_exp_conventions prog /\
  comp ac false prog (bs, n) (k, (f, f')) = (sprog, (bs', n')) /\
  LENGTH (append bs) <= n /\ n - LENGTH (append bs) <= LENGTH (bitmaps t) /\
  isPREFIX (append bs') (DROP (n - LENGTH (append bs)) (bitmaps t)) /\
  get_labels sprog SUBSET loc_check (code t) /\
  wordLang.max_var prog < 2 * f' + 2 * k ->
  exists ck, paid prog s s1 res ck /\ exists (t1 : stackSem.state a c ffi_t) res1,
    evaluate (sprog, set_clock (clock t + ck) t) = (res1, t1) /\
    comp_res ac k f f' s res s1 t1 res1 lens.
Proof. intros ac prog s. exact (comp_goal_all ac (prog, s)). Qed.

End CallCase.
