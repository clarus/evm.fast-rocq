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

From Candidate Require Import SlimPrice SlimSimple SlimBranch SlimIO SlimLoop.
Section CallEnv.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t).

(** Galette-only: [state_rel] for the callee frame of a tail call. *)
Lemma state_rel_call_env ac k f f' fs svc s t lens args1 ss sac :
  state_rel ac k f f' s t lens 0 ->
  (forall n v, lookup n (fromList2 args1) = SOME v -> lookup n (wordSem.locals s) = SOME v) ->
  LENGTH args1 - k = sac -> sac <= f -> sac <= svc ->
  fs = (if svc =? 0 then 0 else svc + 1) ->
  the fs ss = fs ->
  fs - sac <= stack_space t + (f - sac) ->
  state_rel ac k fs svc (wordSem.call_env args1 ss (wordSem.dec_clock s))
    (set_stack_space (stack_space t + (f - sac) - (fs - sac))
       (dec_clock (set_stack_space (stack_space t + (f - sac)) t))) lens 0.
Proof.
  intros H Hargs Hsac Hsf Hsv Hfs Hthe Hno.
  assert (Hfs2 : sac <= fs) by (subst fs; destruct (svc =? 0) eqn:E; [apply N.eqb_eq in E|]; lia).
  sr_destr H. unfold wordSem.call_env, wordSem.dec_clock, dec_clock.
  sr_split; ws_fields; stk_fields; try assumption.
  - rewrite Hclock. reflexivity.
  - lia.
  - destruct (svc =? 0); exact Hfs.
  - apply wf_fromList2.
  - unfold stack_size_rel in *. destruct Hssr as (A1 & A2 & A3). split; [exact (fun _ => Hthe)|]. split; [exact A2|].
    intros sm Hsm. destruct (wordSem.stack_max s) as [m|]; [|discriminate].
    destruct (A3 m eq_refl) as (B1 & B2 & z & B3 & B4).
    rewrite B3 in Hsm |- *. destruct ss as [x|]; [|discriminate]. cbn in Hsm. injection Hsm as <-.
    cbn in Hthe. subst x. split; [|split; [reflexivity|exists z; split; [reflexivity|lia]]].
    unfold MAX. destruct (m <? z + fs) eqn:E; [apply N.ltb_lt in E|apply N.ltb_ge in E]; lia.
  - rewrite !N.add_0_r in *. rewrite !DROP_DROP_EQ in *.
    replace (fs + (stack_space t + (f - sac) - (fs - sac))) with (f + stack_space t) by lia. exact Hsr.
  - intros n v Hn. pose proof (Hargs n v Hn) as Hl. destruct (Hloc n v Hl) as [He Hr]. split; [exact He|].
    rewrite lookup_fromList2' in Hn. destruct (decide _) as [(_ & Hlt)|]; [|discriminate].
    destruct (n / 2 <? k) eqn:Ek; [exact Hr|]. apply N.ltb_ge in Ek. destruct Hr as [Hr Hr2].
    assert (Hsv0 : svc <> 0) by lia.
    assert (Hfs1 : fs = svc + 1) by (rewrite Hfs; apply N.eqb_neq in Hsv0; rewrite Hsv0; reflexivity).
    assert (Hf1 : f <> 0) by lia.
    split; [|lia].
    rewrite oEL_TAKE_lt in Hr |- * by lia. rewrite oEL_DROP in Hr |- *. rewrite <- Hr. f_equal. lia.
Qed.

End CallEnv.

Lemma FRONT_LAST_eq {A} `{Inhabited A} : forall (l : list A), l <> [] -> l = FRONT l ++ [LAST l].
Proof.
  intros l; induction l as [|x l IH]; intros Hn; [congruence|]. destruct l as [|y l]; [reflexivity|].
  cbn [FRONT LAST]. cbn [app]. f_equal. apply IH. discriminate.
Qed.

Lemma wfind_code_props {a} dest (xs : list (word_loc a)) code0 sss args1 prog ss :
  wordSem.find_code dest xs code0 sss = SOME (args1, (prog, ss)) ->
  (exists p ar, lookup p code0 = SOME (ar, prog)) /\ (exists l, xs = args1 ++ l) /\
  LENGTH args1 = (match dest with SOME _ => LENGTH xs | NONE => LENGTH xs - 1 end) /\
  (dest = NONE -> xs <> []).
Proof.
  unfold wordSem.find_code. destruct dest as [p|].
  - destruct (lookup p code0) as [[ar e]|] eqn:El; [|discriminate].
    destruct (LENGTH xs =? ar); [|discriminate]. intros E. injection E as <- <- <-.
    split; [exists p, ar; exact El|]. split; [exists []; rewrite app_nil_r; reflexivity|]. split; [reflexivity|discriminate].
  - destruct (bool_decide (xs = [])) eqn:Ex; [discriminate|]. apply bdf in Ex.
    destruct (LAST xs) as [w|loc n0]; [discriminate|]. destruct (n0 =? 0); [|discriminate].
    destruct (lookup loc code0) as [[ar e]|] eqn:El; [|discriminate].
    destruct (LENGTH xs =? ar + 1); [|discriminate]. intros E. injection E as <- <- <-.
    pose proof (FRONT_LAST_eq xs Ex) as Hfl.
    split; [exists loc, ar; exact El|]. split; [exists [LAST xs]; exact Hfl|].
    split; [|intros _; exact Ex]. rewrite Hfl at 2. rewrite LENGTH_app'. cbn. lia.
Qed.

Lemma ev_call_tail {a c ffi_t} sf dest' (sp : prog a) (T : stackSem.state a c ffi_t) :
  use_stack T -> stack_space T + sf <= LENGTH (stackSem.stack T) -> find_code dest' (regs T) (code T) = SOME sp ->
  evaluate (SeqStackFree sf (Call NONE dest' NONE), T) =
  if clock T =? 0 then (SOME TimeOut, empty_env (set_stack_space (stack_space T + sf) T))
  else let '(r, T') := evaluate (sp, dec_clock (set_stack_space (stack_space T + sf) T)) in
       if bad_fun_return r then (SOME Error, T') else (r, T').
Proof.
  intros Hu Hs Hf. rewrite evaluate_SeqStackFree by (split; [exact Hu|lia]).
  rewrite ev_seq, ev_stackfree, Hu. cbn [negb].
  replace (LENGTH (stackSem.stack T) <? stack_space T + sf) with false by (symmetry; apply N.ltb_ge; lia).
  rewrite ev_call_none. stk_fields. rewrite Hf. rewrite fix_clock_evaluate. reflexivity.
Qed.

Lemma tail_state_eq {a c ffi_t} (T : stackSem.state a c ffi_t) X Y c0 ck : c0 <> 0 ->
  set_stack_space Y (dec_clock (set_stack_space X (set_clock (c0 + ck) T))) =
  set_clock (clock (set_stack_space Y (dec_clock (set_stack_space X (set_clock c0 T)))) + ck)
    (set_stack_space Y (dec_clock (set_stack_space X (set_clock c0 T)))).
Proof. intros H. 
  exact (f_equal (fun n => set_stack_space Y (set_clock n (set_stack_space X T)))
      (ltac:(lia) : (c0 + ck) - 1 = c0 - 1 + ck)). Qed.

Lemma bad_fun_return_compile_result {a} (r : option (wordSem.result a)) :
  bad_fun_return (OPTION_MAP compile_result r) = wordSem.bad_fun_return r.
Proof. destruct r as [[]|]; reflexivity. Qed.

Section CallTailCase.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t).

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "Call_tail" *)
Lemma comp_correct_Call_tail ac dest args h s :
  (forall y, wordSem.eval_lt y (wordLang.Call NONE dest args h, s) -> comp_goal ac y) ->
  comp_goal ac (wordLang.Call NONE dest args h, s).
Proof.
  intros IH. goal_intro. cbn [comp] in Hcomp.
  destruct (call_dest dest args (k, (f, f'))) as [q0 dest'] eqn:Ecd. injection Hcomp as <- <- <-.
  wev Hev.
  destruct (wordSem.get_vars args s) as [xs|] eqn:Egv; [|injection Hev as <- _; congruence].
  destruct (wordSem.bad_dest_args dest args) eqn:Ebd; [injection Hev as <- _; congruence|].
  destruct (wordSem.find_code dest (wordSem.add_ret_loc NONE xs) (wordSem.code s) (wordSem.state_stack_size s))
    as [[args1 [prog ss]]|] eqn:Efc; [|injection Hev as <- _; congruence].
  destruct (bool_decide (h = NONE)) eqn:Eh; [apply bool_decide_spec in Eh; subst h|injection Hev as <- _; congruence].
  pose proof H as HS0. sr_destr HS0.
  destruct (call_dest_lemma ac k f f' s t lens dest args q0 dest' xs NONE) as (t4 & E4 & H4 & HL4 & HS4 & Hfc).
  { split; [rewrite Ebd; discriminate|]. split; [exact H|]. split; [exact Ecd|exact Egv]. }
  destruct (Hfc args1 prog ss Efc) as (bs0 & i0 & bs2 & i2 & fs & sp & Ecp & Hi1 & Hi2 & Hi3 & Hthe & Hfind).
  cbn [wordSem.add_ret_loc] in Efc.
  destruct (wfind_code_props _ _ _ _ _ _ _ Efc) as ((p & ar & Elk) & (lx & Hxs) & HLa1 & Hne).
  destruct (Hcode p prog ar Elk) as (Hpac1 & Hflat1 & _).
  pose proof (dec_clock.get_vars_length_lemma _ _ _ Egv) as HLxs.
  (* argument conventions *)
  unfold post_alloc_conventions in Hpac. cbn [wordLang.every_var wordLang.every_stack_var call_arg_convention] in Hpac.
  assert (Hargs : args = GENLIST (fun x => 2 * x) (LENGTH args)).
  { unfold is_true in Hpac. rewrite !andb_true_iff in Hpac. destruct Hpac as [_ Hp]. apply bool_decide_spec in Hp. exact Hp. }
  cbn [wordLang.max_var] in Hmax. rewrite Hargs, MAX_LIST_GENLIST_evens in Hmax.
  set (sac := LENGTH args1 - k).
  assert (Hsac : stack_arg_count dest' (LENGTH args) k = sac).
  { unfold sac. destruct dest as [pos|]; cbn [call_dest] in Ecd.
    - injection Ecd as <- <-. cbn in HLa1 |- *. rewrite HLa1, HLxs. reflexivity.
    - destruct (LENGTH args =? 0) eqn:E0.
      + apply N.eqb_eq in E0. exfalso. apply (Hne eq_refl). destruct xs; [reflexivity|]. cbn in HLxs. lia.
      + apply N.eqb_neq in E0. destruct (wReg2 (LAST args) (k, (f, f'))) as [x1 r]. injection Ecd as <- <-. cbn in HLa1 |- *. lia. }
  assert (HLa2 : LENGTH args1 <= LENGTH args) by (rewrite <- HLxs; destruct dest; lia).
  assert (Hsf' : sac <= f') by (unfold sac; lia).
  assert (Hsf : sac <= f) by (revert Hff; destruct (f' =? 0) eqn:E; [apply N.eqb_eq in E|apply N.eqb_neq in E]; lia).
  unfold compile_prog in Ecp. cbv zeta in Ecp.
  match type of Ecp with context [comp ?A ?B ?C ?D ?E] => destruct (comp A B C D E) as [q1 [bs3 i3]] eqn:Eq1 end.
  injection Ecp as Esp Efs Ebs2 Ei2. subst sp bs2 i2.
  set (svc := MAX (wordLang.max_var prog DIV 2 + 1 - k) (LENGTH args1 - k)) in *.
  assert (Hsv : sac <= svc) by (unfold svc, sac, MAX; destruct (_ <? _) eqn:E; [apply N.ltb_lt in E|apply N.ltb_ge in E]; lia).
  assert (Hfs2 : sac <= fs) by (rewrite <- Efs; destruct (svc =? 0) eqn:E; [apply N.eqb_eq in E|]; lia).
  rewrite Efs in Hfind, Eq1. change (LENGTH args1 - k) with sac in Hfind.
  pose proof H4 as HS4'. sr_destr HS4'.
  rewrite Hsac.
  pose proof (evaluate_mono _ _ _ _ E4) as [Hbm4 Hcd4]. pose proof (isPREFIX_LENGTH' _ _ Hbm4) as Hlbm4.
  destruct (wordSem.clock s =? 0) eqn:Ec0.
  - injection Hev as <- <-. apply N.eqb_eq in Ec0.
    exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. exists (empty_env (set_stack_space (stack_space t4 + (f - sac)) t4)), (SOME TimeOut). split.
    { rewrite set_clock_add0, (ev_seq_none _ _ _ _ E4), (ev_call_tail (f - sac) dest' _ t4 Hus0 ltac:(lia) Hfind).
      rewrite <- Hclock0, Ec0. reflexivity. }
    cbn [option_map compile_result]. rewrite bd_neq_false.
    unfold wordSem.flush_state, empty_env. ws_fields. stk_fields. split; [symmetry; exact Hffi0|congruence].
  - apply N.eqb_neq in Ec0.
    destruct (wordSem.evaluate (prog, wordSem.call_env args1 ss (wordSem.dec_clock s))) as [res' s'] eqn:Ep.
    destruct (wordSem.bad_fun_return res') eqn:Ebf; injection Hev as <- <-; [congruence|].
    assert (E4c : forall ck, evaluate (q0, set_clock (clock t + ck) t) = (NONE, set_clock (clock t + ck) t4)).
    { intros ck. rewrite (evaluate_call_dest_clock _ _ _ _ _ _ _ _ _ Ecd), E4. reflexivity. }
    assert (Ect : clock t = clock t4) by congruence.
    destruct (stack_space t4 + (f - sac) <? fs - sac) eqn:Eov.
    + apply N.ltb_lt in Eov. exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. eexists. eexists. split.
      { rewrite (ev_seq_none _ _ _ _ (E4c 0)).
        rewrite (ev_call_tail (f - sac) dest' _ (set_clock (clock t + 0) t4) Hus0 ltac:(stk_fields; lia) Hfind).
        stk_fields. replace (clock t + 0 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
        rewrite ev_seq, ev_stackalloc. unfold dec_clock. stk_fields. rewrite Hus0. cbn [negb].
        replace (stack_space t4 + (f - sac) <? fs - sac) with true by (symmetry; apply N.ltb_lt; lia).
        reflexivity. }
      rewrite bd_true' by (destruct res' as [r0|]; [cbn; intros E; injection E as E; apply (compile_result_NOT_2 r0 Hgd), E|discriminate]).
      split; [reflexivity|]. unfold empty_env. stk_fields. split.
      { rewrite Hffi0. exact (clock.evaluate_io_events_mono _ _ _ _ Ep). }
      pose proof (stack_max.evaluate_stack_limit _ _ _ _ Ep) as Hsl'. pose proof (stack_max.evaluate_stack_max _ _ _ _ Ep) as Hsm'.
      unfold wordSem.call_env, wordSem.dec_clock in Hsl', Hsm'. ws_fields. rewrite Hsl'.
      destruct Hssr0 as (A1 & A2 & A3). rewrite A2.
      destruct (wordSem.stack_max s) as [m|] eqn:Esm.
      * destruct (A3 m eq_refl) as (B1 & B2 & z & B3 & B4). rewrite B3 in Hsm'. destruct ss as [x|]; cbn in Hsm'.
        -- cbn in Hthe. subst x. destruct (wordSem.stack_max s') as [y|]; cbn in Hsm' |- *; [|lia].
           unfold MAX in Hsm'. destruct (m <? z + fs) eqn:E; [apply N.ltb_lt in E|apply N.ltb_ge in E]; lia.
        -- rewrite Hsm'. cbn. lia.
      * rewrite Hsm'. cbn. lia.
    + apply N.ltb_ge in Eov.
      assert (Hargsl : forall n0 v, lookup n0 (fromList2 args1) = SOME v -> lookup n0 (wordSem.locals s) = SOME v).
      { intros n0 v Hl. apply (get_vars_fromList2_eq args s xs n0 v). split; [rewrite <- Hargs; exact Egv|].
        apply (lookup_fromList2_prefix n0 args1 xs v). split; [apply isPREFIX_iff; exists lx; exact Hxs|exact Hl]. }
      pose proof (state_rel_call_env ac k f f' fs svc s t4 lens args1 ss sac H4 Hargsl eq_refl Hsf Hsv (eq_sym Efs) Hthe Eov) as H5.
      set (T5 := set_stack_space (stack_space t4 + (f - sac) - (fs - sac)) (dec_clock (set_stack_space (stack_space t4 + (f - sac)) t4))) in H5.
      destruct (IH (prog, wordSem.call_env args1 ss (wordSem.dec_clock s))) with k fs svc res' s' T5 bs0 i0 bs3 i3 q1 lens
        as (ck & Paid1 & t1 & res1 & Eq & HR).
      { right. unfold wordSem.call_env, wordSem.dec_clock. cbn [snd]. ws_fields. split; [reflexivity|]. left. lia. }
      { split; [exact Ep|]. split; [exact Hres|]. split; [exact H5|]. split; [exact Hpac1|]. split; [exact Hflat1|].
        split; [exact Eq1|]. split; [exact Hi1|]. split; [unfold T5, dec_clock; stk_fields; lia|].
        split; [unfold T5, dec_clock; stk_fields; eapply isPREFIX_TRANS; split; [exact Hi3|apply isPREFIX_DROP; exact Hbm4]|].
        split.
        - pose proof (find_code_IMP_get_labels _ _ _ _ Hfind) as Hgl. intros z Hz. unfold T5, dec_clock. stk_fields.
          apply Hgl. cbn [get_labels]. right. exact Hz.
        - unfold svc. pose proof (N.div_mod (wordLang.max_var prog) 2 ltac:(lia)) as D1.
          pose proof (N.mod_lt (wordLang.max_var prog) 2 ltac:(lia)) as D2.
          unfold MAX. destruct (_ <? _) eqn:E; [apply N.ltb_lt in E|apply N.ltb_ge in E]; lia. }
      exists ck. split.
      { eapply paid_larger;[|refine (enter_payment _ _ _ _ _ _ _ _ Elk Efc _ _ Ep Paid1);[reflexivity|]].
        - cbn [ticket bill depth];lia.
        - unfold wordSem.call_env,wordSem.dec_clock;ws_fields;lia. }
      exists t1, res1. split.
      { rewrite (ev_seq_none _ _ _ _ (E4c ck)).
        rewrite (ev_call_tail (f - sac) dest' _ (set_clock (clock t + ck) t4) Hus0 ltac:(stk_fields; lia) Hfind).
        stk_fields. replace (clock t + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia).
        rewrite ev_seq, ev_stackalloc.
        assert (ES : set_stack_space (stack_space (dec_clock (set_stack_space (stack_space t4 + (f - sac)) (set_clock (clock t + ck) t4))) - (fs - sac))
                       (dec_clock (set_stack_space (stack_space t4 + (f - sac)) (set_clock (clock t + ck) t4))) = set_clock (clock T5 + ck) T5).
        { rewrite Ect. unfold T5. exact (f_equal (fun n => set_clock n
          (set_stack_space (stack_space t4 + (f - sac) - (fs - sac)) t4))
          (ltac:(lia) : (clock t4 + ck) - 1 = clock t4 - 1 + ck)). }
        replace (use_stack (dec_clock (set_stack_space (stack_space t4 + (f - sac)) (set_clock (clock t + ck) t4)))) with true by (symmetry; exact Hus0).
        replace (stack_space (dec_clock (set_stack_space (stack_space t4 + (f - sac)) (set_clock (clock t + ck) t4))) <? fs - sac)
          with false by (symmetry; apply N.ltb_ge; unfold dec_clock; stk_fields; lia).
        cbn [negb]. rewrite ES, Eq.
        destruct (decide (OPTION_MAP compile_result res' = res1)) as [<-|Hne1].
        - rewrite bad_fun_return_compile_result, Ebf. reflexivity.
        - rewrite bd_true' in HR by exact Hne1. destruct HR as (-> & _). reflexivity. }
      destruct res' as [[]|]; cbn [wordSem.bad_fun_return] in Ebf; try discriminate Ebf; exact HR.
Qed.

End CallTailCase.
