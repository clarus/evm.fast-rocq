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

From Candidate Require Import SlimPrice SlimSimple SlimBranch WShare.
Lemma ev_codebufferwrite {a c ffi_t} r1 r2 (X : stackSem.state a c ffi_t) :
  evaluate (CodeBufferWrite r1 r2, X) =
  match stackSem.get_var r1 X, stackSem.get_var r2 X with
  | SOME (Word w1), SOME (Word w2) =>
      match wordSem.buffer_write (code_buffer X) w1 (w2w w2) with
      | SOME new_cb => (NONE, set_code_buffer new_cb X)
      | _ => (SOME Error, X)
      end
  | _, _ => (SOME Error, X)
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma ev_databufferwrite {a c ffi_t} r1 r2 (X : stackSem.state a c ffi_t) :
  evaluate (DataBufferWrite r1 r2, X) =
  if negb (use_stack X) then (SOME Error, X) else
  match stackSem.get_var r1 X, stackSem.get_var r2 X with
  | SOME (Word w1), SOME (Word w2) =>
      match wordSem.buffer_write (data_buffer X) w1 w2 with
      | SOME new_db => (NONE, set_data_buffer new_db X)
      | _ => (SOME Error, X)
      end
  | _, _ => (SOME Error, X)
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Section BufferCases.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t).

Lemma load12_clock0 ac k f f' s t lens r2 r3 l l' n2 n3 w2 w3 (P : prog a) :
  state_rel ac k f f' s t lens 0 ->
  wReg1 r2 (k, (f, f')) = (l, n2) -> EVEN r2 -> wordSem.get_var r2 s = SOME w2 ->
  wReg2 r3 (k, (f, f')) = (l', n3) -> EVEN r3 -> wordSem.get_var r3 s = SOME w3 ->
  exists t1, evaluate (wStackLoad (l ++ l') P, t) = evaluate (P, t1) /\ state_rel ac k f f' s t1 lens 0 /\
    stackSem.get_var n2 t1 = SOME w2 /\ stackSem.get_var n3 t1 = SOME w3 /\
    LENGTH (stackSem.stack t1) = LENGTH (stackSem.stack t) /\ stack_space t1 = stack_space t.
Proof.
  intros H Hw2 He2 Hg2 Hw3 He3 Hg3.
  destruct (load12 ac k f f' s t lens r2 r3 l l' n2 n3 w2 w3 P H Hw2 He2 Hg2 Hw3 He3 Hg3) as (t1 & E & H1 & G2 & G3 & L1 & S1 & _).
  exists t1. auto 10.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "CodeBufferWrite" *)
Lemma comp_correct_CodeBufferWrite ac r1 r2 s : comp_goal ac (wordLang.CodeBufferWrite r1 r2, s).
Proof.
  goal_intro. wev Hev.
  destruct (wordSem.get_var r1 s) as [[w1|]|] eqn:E1; try (injection Hev as <- _; congruence).
  destruct (wordSem.get_var r2 s) as [[w2|]|] eqn:E2; try (injection Hev as <- _; congruence).
  destruct (wordSem.buffer_write (wordSem.code_buffer s) w1 (w2w w2)) as [cb|] eqn:Eb; injection Hev as <- <-; [|congruence].
  pac Hpac.
  cbn [comp] in Hcomp. destruct (wReg1 r1 (k, (f, f'))) as [l1 n1'] eqn:Ew1. destruct (wReg2 r2 (k, (f, f'))) as [l2 n2'] eqn:Ew2.
  injection Hcomp as <- <- <-.
  destruct (load12 ac k f f' s t lens r1 r2 l1 l2 n1' n2' _ _ (CodeBufferWrite n1' n2') H Ew1 ltac:(assumption) E1 Ew2 ltac:(assumption) E2)
    as (t1 & E & HT1 & G1 & G2 & _).
  exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. rewrite set_clock_add0, E, ev_codebufferwrite, G1, G2.
  pose proof HT1 as HS0. sr_destr HS0. rewrite Hcb, Eb.
  eexists; eexists; split; [reflexivity|]. cbn [option_map]. rewrite bd_neq_false.
  sr_split; ws_fields; stk_fields; try assumption; reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "DataBufferWrite" *)
Lemma comp_correct_DataBufferWrite ac r1 r2 s : comp_goal ac (wordLang.DataBufferWrite r1 r2, s).
Proof.
  goal_intro. wev Hev.
  destruct (wordSem.get_var r1 s) as [[w1|]|] eqn:E1; try (injection Hev as <- _; congruence).
  destruct (wordSem.get_var r2 s) as [[w2|]|] eqn:E2; try (injection Hev as <- _; congruence).
  destruct (wordSem.buffer_write (wordSem.data_buffer s) w1 w2) as [db|] eqn:Eb; injection Hev as <- <-; [|congruence].
  pac Hpac.
  cbn [comp] in Hcomp. destruct (wReg1 r1 (k, (f, f'))) as [l1 n1'] eqn:Ew1. destruct (wReg2 r2 (k, (f, f'))) as [l2 n2'] eqn:Ew2.
  injection Hcomp as <- <- <-.
  destruct (load12 ac k f f' s t lens r1 r2 l1 l2 n1' n2' _ _ (DataBufferWrite n1' n2') H Ew1 ltac:(assumption) E1 Ew2 ltac:(assumption) E2)
    as (t1 & E & HT1 & G1 & G2 & _).
  exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. rewrite set_clock_add0, E, ev_databufferwrite.
  pose proof HT1 as HS0. sr_destr HS0. unfold is_true in Hus. rewrite Hus. cbn [negb]. rewrite G1, G2.
  rewrite Hdb, Eb.
  eexists; eexists; split; [reflexivity|]. cbn [option_map]. rewrite bd_neq_false.
  assert (Hbw : LENGTH (wordSem.buffer_buffer db) + wordSem.space_left db =
                LENGTH (wordSem.buffer_buffer (wordSem.data_buffer s)) + wordSem.space_left (wordSem.data_buffer s)).
  { unfold wordSem.buffer_write in Eb. destruct (_ && _) eqn:Ec; [|discriminate]. apply andb_prop in Ec as [_ Ec].
    apply N.ltb_lt in Ec. injection Eb as <-. cbn. rewrite LENGTH_app'. cbn [LENGTH]. lia. }
  sr_split; ws_fields; stk_fields; try assumption; try reflexivity. lia.
Qed.

End BufferCases.

Lemma ev_ffi {a c ffi_t} i ptr len ptr2 len2 ret (X : stackSem.state a c ffi_t) :
  evaluate (FFI i ptr len ptr2 len2 ret, X) =
  match stackSem.get_var len X, stackSem.get_var ptr X, stackSem.get_var len2 X, stackSem.get_var ptr2 X with
  | SOME (Word w), SOME (Word w2), SOME (Word w3), SOME (Word w4) =>
      match read_bytearray w2 (w2n w) (wordSem.mem_load_byte_aux (memory X) (mdomain X) (be X)),
            read_bytearray w4 (w2n w3) (wordSem.mem_load_byte_aux (memory X) (mdomain X) (be X)) with
      | SOME bytes, SOME bytes2 =>
          match call_FFI (ffi X) (ExtCall i) bytes bytes2 with
          | FFI_final outcome => (SOME (FinalFFI outcome), X)
          | FFI_return new_ffi new_bytes =>
              let new_m := wordSem.write_bytearray w4 new_bytes (memory X) (mdomain X) (be X) in
              (NONE, set_ffi new_ffi (set_fp_regs FEMPTY
                       (set_regs (DRESTRICT (regs X) (ffi_save_regs X)) (set_memory new_m X))))
          end
      | _, _ => (SOME Error, X)
      end
  | _, _, _, _ => (SOME Error, X)
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Section FFICase.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t).

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "FFI" *)
Lemma comp_correct_FFI ac i p1 l1 p2 l2 names s : comp_goal ac (wordLang.FFI i p1 l1 p2 l2 names, s).
Proof.
  goal_intro. wev Hev.
  unfold post_alloc_conventions in Hpac. cbn [wordLang.every_var wordLang.every_stack_var call_arg_convention] in Hpac.
  apply andb_prop in Hpac as [Hpac Hconv]. apply andb_prop in Hpac as [_ Hst]. to_prop. subst p1 l1 p2 l2.
  cbn [comp] in Hcomp. injection Hcomp as <- <- <-.
  pose proof H as HS0. sr_destr HS0.
  assert (G : forall x w, wordSem.get_var (2 * x) s = SOME w -> x < k -> FLOOKUP (regs t) x = SOME w).
  { intros x w Hg Hx. apply (state_rel_get_var_imp ac k f f' s t lens 0 x w). auto. }
  exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. rewrite set_clock_add0, ev_ffi. unfold stackSem.get_var.
  replace (4 DIV 2) with 2 by reflexivity. replace (2 DIV 2) with 1 by reflexivity.
  replace (8 DIV 2) with 4 by reflexivity. replace (6 DIV 2) with 3 by reflexivity.
  destruct (wordSem.get_var 4 s) as [[w|]|] eqn:E4; try (injection Hev as <- _; congruence).
  destruct (wordSem.get_var 2 s) as [[w2|]|] eqn:E2; try (injection Hev as <- _; congruence).
  destruct (wordSem.get_var 8 s) as [[w3|]|] eqn:E8; try (injection Hev as <- _; congruence).
  destruct (wordSem.get_var 6 s) as [[w4|]|] eqn:E6; try (injection Hev as <- _; congruence).
  rewrite (G 2 (Word w)) by (exact E4 || lia). rewrite (G 1 (Word w2)) by (exact E2 || lia).
  rewrite (G 4 (Word w3)) by (exact E8 || lia). rewrite (G 3 (Word w4)) by (exact E6 || lia).
  destruct (wordSem.cut_env names (wordSem.locals s)) as [env|] eqn:Ecut; [|injection Hev as <- _; congruence].
  rewrite Hmem, Hmd, Hbe, Hffi.
  destruct (read_bytearray w2 (w2n w) _) as [bytes|]; [|injection Hev as <- _; congruence].
  destruct (read_bytearray w4 (w2n w3) _) as [bytes2|]; [|injection Hev as <- _; congruence].
  destruct (call_FFI (wordSem.ffi s) (ExtCall i) bytes bytes2) as [nf nb|o] eqn:Ef; injection Hev as <- <-.
  - eexists; eexists; split; [reflexivity|]. cbn [option_map]. rewrite bd_neq_false. cbv zeta.
    sr_split; ws_fields; stk_fields; try assumption; try reflexivity.
    + unfold wordSem.cut_env, wordSem.cut_envs, wordSem.cut_names in Ecut.
      destruct (classical_dec _); [|discriminate]. destruct (classical_dec _); [|discriminate].
      injection Ecut as <-. apply wf_union. split; apply wf_inter.
    + intros n0 v Hn0. unfold wordSem.cut_env, wordSem.cut_envs, wordSem.cut_names in Ecut.
      destruct (classical_dec _); [|discriminate]. destruct (classical_dec _); [|discriminate].
      injection Ecut as <-. rewrite lookup_union, !lookup_inter in Hn0.
      assert (Hdm : exists u, lookup n0 (FST names) = SOME u \/ lookup n0 (SND names) = SOME u).
      { destruct (lookup n0 (wordSem.locals s)); [|destruct (lookup n0 (SND names)), (lookup n0 (FST names)); discriminate].
        destruct (lookup n0 (SND names)) eqn:E1; [eauto|]. destruct (lookup n0 (FST names)) eqn:E3; [eauto|discriminate]. }
      assert (Hl : lookup n0 (wordSem.locals s) = SOME v).
      { destruct (lookup n0 (wordSem.locals s)); [|destruct (lookup n0 (SND names)), (lookup n0 (FST names)); discriminate].
        destruct (lookup n0 (SND names)); [exact Hn0|]. destruct (lookup n0 (FST names)); [exact Hn0|discriminate]. }
      destruct (Hloc n0 v Hl) as [He Hr]. split; [exact He|].
      destruct Hdm as [u Hu].
      assert (Hk2 : 2 * k <= n0).
      { apply N.leb_le. apply (every_name_dom _ _ _ Hst). destruct Hu as [Hu|Hu]; [left|right]; apply domain_lookup; eauto. }
      replace (n0 DIV 2 <? k) with false in Hr |- * by (symmetry; apply N.ltb_ge; apply N.div_le_lower_bound; lia).
      exact Hr.
  - eexists; eexists; split; [reflexivity|]. cbn [option_map compile_result]. rewrite bd_neq_false.
    unfold wordSem.flush_state. ws_fields. split; [symmetry; exact Hffi|exact Hclock].
Qed.

End FFICase.

Section ShareInstCase.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t).

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "ShareInst" *)
Lemma comp_correct_ShareInst ac op v exp s : comp_goal ac (wordLang.ShareInst op v exp, s).
Proof.
  goal_intro.
  destruct (flat_exp_conventions_ShareInst_exp_simp op v exp Hflat) as [[ad ->]|(ad & off & ->)].
  - rewrite evaluate_ShareInst_Var_eq_Op_Add in Hev.
    unfold post_alloc_conventions in Hpac. cbn [wordLang.every_var wordLang.every_stack_var call_arg_convention wordLang.every_var_exp] in Hpac.
    winst_prep. cbn [wordLang.max_var wordLang.max_var_exp] in Hmax. rewrite MAX_lt_iff in Hmax. destruct Hmax as [Hm1 Hm2].
    cbn [comp wordLang.exp_to_addr] in Hcomp. injection Hcomp as <- <- <-.
    rewrite (even_div2 v ltac:(assumption)), (even_div2 ad ltac:(assumption)) in Hev |- *.
    destruct (evaluate_ShareInst_correct_lemma ac k f f' s t lens op (v / 2) (ad / 2) (n2w 0) res s1)
      as (ck & Paid & t1 & E & HR).
    { split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [apply N.Div0.div_lt_upper_bound; lia|apply N.Div0.div_lt_upper_bound; lia]. }
    exists ck. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. exists t1, (OPTION_MAP compile_result res). rewrite N.add_comm. split; [exact E|]. rewrite bd_neq_false.
    destruct HR as [(-> & HR)|(fv & -> & HR1 & HR2)]; [exact HR|]. split; assumption.
  - unfold post_alloc_conventions in Hpac. cbn [wordLang.every_var wordLang.every_stack_var call_arg_convention wordLang.every_var_exp] in Hpac.
    cbn [EVERY wordLang.every_var_exp] in Hpac.
    winst_prep. cbn [wordLang.max_var wordLang.max_var_exp MAX_LIST List.map] in Hmax. rewrite !MAX_lt_iff in Hmax.
    cbn [comp wordLang.exp_to_addr] in Hcomp. injection Hcomp as <- <- <-.
    rewrite (even_div2 v ltac:(assumption)), (even_div2 ad ltac:(assumption)) in Hev |- *.
    destruct (evaluate_ShareInst_correct_lemma ac k f f' s t lens op (v / 2) (ad / 2) off res s1)
      as (ck & Paid & t1 & E & HR).
    { split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; apply N.Div0.div_lt_upper_bound; lia. }
    exists ck. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. exists t1, (OPTION_MAP compile_result res). rewrite N.add_comm. split; [exact E|]. rewrite bd_neq_false.
    destruct HR as [(-> & HR)|(fv & -> & HR1 & HR2)]; [exact HR|]. split; assumption.
Qed.

End ShareInstCase.

Lemma cut_env_lookup {a} (names : wordLang.cutsets) (l env : num_map (word_loc a)) n v :
  wordSem.cut_env names l = SOME env -> lookup n env = SOME v ->
  lookup n l = SOME v /\ (n IN domain (FST names) \/ n IN domain (SND names)).
Proof.
  unfold wordSem.cut_env, wordSem.cut_envs, wordSem.cut_names. intros Hc Hn.
  destruct (classical_dec _); [|discriminate]. destruct (classical_dec _); [|discriminate].
  injection Hc as <-. rewrite lookup_union, !lookup_inter in Hn.
  destruct (lookup n l) eqn:El; [|destruct (lookup n (SND names)), (lookup n (FST names)); discriminate].
  destruct (lookup n (SND names)) eqn:E1.
  - injection Hn as <-. split; [reflexivity|right; apply domain_lookup; eauto].
  - destruct (lookup n (FST names)) eqn:E2; [|discriminate]. injection Hn as <-.
    split; [reflexivity|left; apply domain_lookup; eauto].
Qed.

Lemma cut_env_wf {a} (names : wordLang.cutsets) (l env : num_map (word_loc a)) :
  wordSem.cut_env names l = SOME env -> sptree.wf env.
Proof.
  unfold wordSem.cut_env, wordSem.cut_envs, wordSem.cut_names. intros Hc.
  destruct (classical_dec _); [|discriminate]. destruct (classical_dec _); [|discriminate].
  injection Hc as <-. apply wf_union. split; apply wf_inter.
Qed.

Lemma ev_install {a c ffi_t} ptr len dptr dlen ret (X : stackSem.state a c ffi_t) :
  evaluate (Install ptr len dptr dlen ret, X) =
  match stackSem.get_var ptr X, stackSem.get_var len X, stackSem.get_var dptr X, stackSem.get_var dlen X with
  | SOME (Word w1), SOME (Word w2), SOME (Word w3), SOME (Word w4) =>
      let '(cfg, (progs, bm)) := compile_oracle X 0 in
      match wordSem.buffer_flush (code_buffer X) w1 w2,
            (if use_stack X then wordSem.buffer_flush (data_buffer X) w3 w4
             else SOME (bm, data_buffer X)) with
      | SOME (bytes, cb), SOME (data, db) =>
          let new_oracle := shift_seq 1 (compile_oracle X) in
          match compile X cfg progs, progs with
          | SOME (bytes', cfg'), (k, prog0) :: _ =>
              if andb (andb (bool_decide (bytes = bytes')) (bool_decide (data = bm)))
                      ⌜FST (new_oracle 0) = cfg'⌝ then
                (NONE, set_compile_oracle new_oracle
                    (set_fp_regs FEMPTY
                      (set_regs (DRESTRICT (regs X) (ffi_save_regs X) |+ (ptr, Loc k 0))
                        (set_code (sptree.union (code X) (sptree.fromAList progs))
                          (set_data_buffer db
                            (set_code_buffer cb
                              (set_bitmaps (bitmaps X ++ bm) X)))))))
              else (SOME Error, X)
          | _, _ => (SOME Error, X)
          end
      | _, _ => (SOME Error, X)
      end
  | _, _, _, _ => (SOME Error, X)
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Section InstallCase.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t).

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "Install" *)
Lemma comp_correct_Install ac p1 l1 p2 l2 names s : comp_goal ac (wordLang.Install p1 l1 p2 l2 names, s).
Proof.
  goal_intro. wev Hev.
  destruct (wordSem.cut_env names (wordSem.locals s)) as [env|] eqn:Ecut; [|injection Hev as <- _; congruence].
  destruct (wordSem.get_var p1 s) as [[w1|]|] eqn:E1; try (injection Hev as <- _; congruence).
  destruct (wordSem.get_var l1 s) as [[w2|]|] eqn:E2; try (injection Hev as <- _; congruence).
  destruct (wordSem.get_var p2 s) as [[w3|]|] eqn:E3; try (injection Hev as <- _; congruence).
  destruct (wordSem.get_var l2 s) as [[w4|]|] eqn:E4; try (injection Hev as <- _; congruence).
  destruct (wordSem.compile_oracle s 0) as [[bm0 cfg0] progs] eqn:Eo.
  destruct (wordSem.buffer_flush (wordSem.code_buffer s) w1 w2) as [[bytes cb]|] eqn:Ecb; [|injection Hev as <- _; congruence].
  destruct (wordSem.buffer_flush (wordSem.data_buffer s) w3 w4) as [[data db]|] eqn:Edb; [|injection Hev as <- _; congruence].
  cbv zeta in Hev.
  destruct (wordSem.compile s (bm0, cfg0) progs) as [[bytes' [data' cfg']]|] eqn:Ec; [|injection Hev as <- _; congruence].
  destruct progs as [|[k' prog'] progs]; [injection Hev as <- _; congruence|].
  destruct (_ && _ && _) eqn:Eb; [|injection Hev as <- _; congruence].
  injection Hev as <- <-.
  apply andb_prop in Eb as [Eb Eo1]. apply andb_prop in Eb as [Eby Eda].
  apply bool_decide_spec in Eby, Eda, Eo1. subst bytes' data'.
  unfold shift_seq in Eo1. cbn [N.add] in Eo1.
  unfold post_alloc_conventions in Hpac. cbn [wordLang.every_var wordLang.every_stack_var call_arg_convention] in Hpac.
  apply andb_prop in Hpac as [Hpac Hconv]. apply andb_prop in Hpac as [Hpac Hst].
  apply andb_prop in Hpac as [Hpac _]. apply andb_prop in Hpac as [Hpac He4]. apply andb_prop in Hpac as [Hpac He3].
  apply is_phy_var_EVEN in He3, He4. apply andb_prop in Hconv as [Hc1 Hc2]. apply N.eqb_eq in Hc1, Hc2. subst p1 l1.
  cbn [comp] in Hcomp. destruct (wReg1 p2 (k, (f, f'))) as [l3 r3] eqn:Ew3. destruct (wReg2 l2 (k, (f, f'))) as [l4 r4] eqn:Ew4.
  injection Hcomp as <- <- <-. replace (2 DIV 2) with 1 by reflexivity. replace (4 DIV 2) with 2 by reflexivity.
  destruct (load12 ac k f f' s t lens p2 l2 l3 l4 r3 r4 _ _ (Install 1 2 r3 r4 0) H Ew3 He3 E3 Ew4 He4 E4)
    as (T & ET & HT & G3 & G4 & LT & ST & _).
  pose proof HT as HS0. sr_destr HS0.
  assert (G1 : FLOOKUP (regs T) 1 = SOME (Word w1)) by (apply (state_rel_get_var_imp ac k f f' s T lens 0 1); split; [exact HT|]; split; [exact E1|lia]).
  assert (G2 : FLOOKUP (regs T) 2 = SOME (Word w2)) by (apply (state_rel_get_var_imp ac k f f' s T lens 0 2); split; [exact HT|]; split; [exact E2|lia]).
  (* the stackLang oracle and compiler *)
  destruct (compile_word_to_stack ac false k ((k', prog') :: progs) (Nil, bm0)) as [progs2 [fs [bm1 n1]]] eqn:Ecw.
  pose proof (MAP_FST_compile_word_to_stack _ _ _ _ _ _ _ Ecw) as HMF.
  destruct progs2 as [|[k2 p2'] progs2]; [discriminate|]. injection HMF as Ek2 HMF. subst k2.
  rewrite Hcomp in Ec. cbv beta iota in Ec. rewrite Ecw in Ec.
  destruct (compile T cfg0 ((k', p2') :: progs2)) as [[bytesS cfgS]|] eqn:EcS; [|discriminate].
  cbn [option_map] in Ec. injection Ec as <- <- <-.
  assert (HL0 : LENGTH (append (@Nil (word a))) <= bm0) by (change (LENGTH (append (@Nil (word a)))) with 0; lia).
  destruct (compile_word_to_stack_IMP_LENGTH _ _ _ _ _ _ _ _ _ _ (conj Ecw HL0)) as [HLn0 HLn1].
  change (LENGTH (append (@Nil (word a)))) with 0 in HLn1.
  assert (Hcon0 := Hcon 0). rewrite Eo in Hcon0. destruct Hcon0 as (Hpa0 & Hfl0 & Hrs0 & Hsc0 & Hbm0).
  specialize (Hbm0 eq_refl).
  exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. rewrite set_clock_add0, ET, ev_install. unfold stackSem.get_var in *. rewrite G1, G2, G3, G4.
  rewrite Hco. cbv beta. rewrite Eo. rewrite Ecw. cbv beta iota zeta.
  rewrite Hcb, Ecb. unfold is_true in Hus. rewrite Hus, Hdb, Edb. rewrite EcS.
  destruct (wordSem.compile_oracle s 1) as [[bm2 cfg2] progs3] eqn:Eo1'. cbn [FST fst] in Eo1. injection Eo1 as -> ->.
  match goal with |- exists _ _, (if ?b then _ else _) = _ /\ _ => replace b with true end.
  2:{ symmetry. apply andb_true_iff. split; [apply andb_true_iff; split|]; apply bool_decide_spec; [reflexivity|reflexivity|].
      unfold shift_seq. cbv beta. replace (0 + 1) with 1 by reflexivity. rewrite Eo1'.
      destruct (compile_word_to_stack ac false k progs3 (Nil, n1)) as [? [? ?]]. reflexivity. }
  eexists; eexists; split; [reflexivity|]. cbn [option_map]. rewrite bd_neq_false.
  sr_split; ws_fields; stk_fields; try assumption; try reflexivity.
  - intros n0. unfold shift_seq. pose proof (Hcon (n0 + 1)) as Hc.
    destruct (wordSem.compile_oracle s (n0 + 1)) as [[b0 c0'] p0] eqn:Eon. destruct Hc as (A1 & A2 & A3 & A4 & _).
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. intros ->.
    replace (0 + 1) with 1 in Eon by reflexivity. rewrite Eo1' in Eon. injection Eon as <- _ _.
    rewrite LENGTH_app'. lia.
  - rewrite !domain_union, Hdom.
    change (insert k' prog' (fromAList progs)) with (fromAList ((k', prog') :: progs)).
    rewrite !domain_fromAList. cbn [List.map fst]. rewrite HMF.
    apply set_ext. intros x. unfold pred_set.INSERT, pred_set.IN. tauto.
  - change (insert k' prog' (fromAList progs)) with (fromAList ((k', prog') :: progs)).
    intros n0 wp ac' Hl. rewrite lookup_union in Hl.
    destruct (lookup n0 (wordSem.code s)) as [[ac0 wp0]|] eqn:El.
    + injection Hl as -> ->. destruct (Hcode n0 _ _ El) as (C1 & C2 & bs0 & i & bs2 & i2 & f0 & sp & Hc & Hi1 & Hi2 & Hi3 & Hi4 & Hi5).
      split; [exact C1|]. split; [exact C2|]. exists bs0, i, bs2, i2, f0, sp.
      split; [exact Hc|]. split; [exact Hi1|]. split; [rewrite LENGTH_app'; lia|].
      split; [apply isPREFIX_iff in Hi3 as [l Hl']; apply isPREFIX_iff; exists (l ++ append bm1);
              rewrite DROP_skipn, skipn_app, <- DROP_skipn, Hl', <- app_assoc; f_equal;
              pose proof (LENGTH_length (bitmaps T)) as HLb; replace (N.to_nat (i - LENGTH (append bs0)) - length (bitmaps T))%nat with 0%nat by lia; reflexivity|].
      split; [rewrite lookup_union, Hi4; reflexivity|]. reflexivity.
    + rewrite lookup_fromAList in Hl.
      assert (Hm : In (n0, (ac', wp)) ((k', prog') :: progs)) by (apply ALOOKUP_In; exact Hl).
      pose proof (EVERY_In _ _ _ Hpa0 Hm) as C1. pose proof (EVERY_In _ _ _ Hfl0 Hm) as C2.
      pose proof (EVERY_In _ _ _ Hrs0 Hm) as C3. pose proof (EVERY_In _ _ _ Hsc0 Hm) as C4. cbn in C1, C2, C3, C4.
      split; [exact C1|]. split; [exact C2|].
      destruct (compile_word_to_stack_IMP_ALOOKUP ac false ((k', prog') :: progs) k Nil bm0 ((k', p2') :: progs2) fs bm1 n1 n0 ac' wp
                  (bitmaps T ++ append bm1)) as (bs0 & i & bs2 & i2 & f0 & sp & Hc & Hi1 & Hi2 & Hi3 & Hi4).
      { split; [exact Ecw|]. split; [exact Hl|]. split; [exact HL0|].
        change (LENGTH (append (@Nil (word a)))) with 0. split; [rewrite LENGTH_app'; lia|].
        rewrite N.sub_0_r, Hbm0, DROP_skipn, skipn_app, LENGTH_length, Nat2N.id, skipn_all, Nat.sub_diag. cbn [skipn app].
        apply isPREFIX_REFL. }
      exists bs0, i, bs2, i2, f0, sp. split; [exact Hc|]. split; [exact Hi1|]. split; [exact Hi2|]. split; [exact Hi3|].
      split; [|reflexivity]. rewrite lookup_union, lookup_fromAList.
      assert (Hnt : lookup n0 (code T) = NONE).
      { destruct (lookup n0 (code T)) eqn:ET0; [|reflexivity]. exfalso.
        assert (Hd : n0 IN domain (code T)) by (apply domain_lookup; eauto). rewrite Hdom in Hd.
        unfold pred_set.INSERT, pred_set.IN in Hd. destruct Hd as [->|[->|Hd]].
        - revert C3. cbn. discriminate.
        - revert C4. cbn. discriminate.
        - apply domain_lookup in Hd as [v Hv]. congruence. }
      rewrite Hnt. exact Hi4.
  - rewrite lookup_union, Hraise. reflexivity.
  - rewrite lookup_union, Hsc. reflexivity.
  - unfold wordSem.buffer_flush in Edb. destruct (_ && _); [|discriminate]. injection Edb as Edata <-.
    cbn. rewrite LENGTH_app', <- Edata. lia.
  - rewrite LENGTH_app'. lia.
  - destruct (bitmaps T) as [|b0 bl]; [cbn in Hbm1; lia|]. exact Hhd.
  - apply wf_insert. eapply cut_env_wf, Ecut.
  - unfold stack_size_rel in *. destruct Hssr as (A & B & _). split; [exact A|]. split; [exact B|]. intros sm Hsm. discriminate.
  - destruct Hsr as (S1 & st & Ha & Hh & Hr). split; [exact S1|]. exists st.
    split; [apply abs_stack_bitmaps_prefix, Ha|]. split; [exact Hh|exact Hr].
  - intros n0 v Hn0. rewrite lookup_insert in Hn0. destruct (decide (n0 = 2)) as [->|Hn2].
    + injection Hn0 as <-. split; [reflexivity|]. replace (2 DIV 2) with 1 by reflexivity.
      rewrite (proj2 (N.ltb_lt 1 k)) by lia. rewrite FLOOKUP_UPDATE, decide_True by reflexivity. reflexivity.
    + destruct (cut_env_lookup _ _ _ _ _ Ecut Hn0) as [Hl Hd]. destruct (Hloc n0 v Hl) as [He Hr]. split; [exact He|].
      assert (Hk2 : 2 * k <= n0) by (apply N.leb_le; exact (every_name_dom _ _ _ Hst Hd)).
      replace (n0 DIV 2 <? k) with false in Hr |- * by (symmetry; apply N.ltb_ge; apply N.div_le_lower_bound; lia).
      exact Hr.
Qed.

End InstallCase.

