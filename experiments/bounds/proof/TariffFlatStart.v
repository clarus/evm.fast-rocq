(** Quantitative adaptation of Galette stack_to_labProof at the pinned revision. See stack.py. *)
From Galette Require Import Base Classical.
From Stdlib Require Import Setoid.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.examples.machine_code.hoare_triple Require Import set_sep.
From Galette.HOL.src.finite_maps Require Import finite_map alist sptree.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.HOL.src.floating_point Require Import binary_ieee machine_ieee.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.semantics Require fpSem.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.encoders.asm Require asmSem.
From Galette.cakeml.compiler.backend Require Import backend_common labLang.
From Galette.cakeml.compiler.backend.semantics Require Import labSem labProps.
From Galette.cakeml.compiler.backend Require Import stack_to_lab.
From Galette.cakeml.compiler.backend Require Import stackLang.
From Galette.cakeml.compiler.backend Require wordLang stack_alloc stack_remove stack_names
  stack_rawcall data_to_word bvl_to_bvi.
From Galette.cakeml.compiler.backend.semantics Require wordSem targetSem backendProps.
From Galette.cakeml.compiler.backend.semantics Require Import stackSem stackProps.
From Galette.cakeml.compiler.backend.proofs Require stack_allocProof stack_removeProof
  stack_namesProof stack_rawcallProof word_gcFunctions.
From Galette.cakeml.compiler.backend.proofs Require lab_filterProof.
Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
  mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


From Candidate Require Import FlattenSupport.
From Candidate Require Import TariffStackPrice.
From Candidate Require Import TariffFlatLeaf TariffFlatComplete.
From Candidate Require Import TariffFlatTop.
Section Start.
Context {a : N} {c ffi_t : Type}.
Theorem flatten_call_cost : forall m start (s1 : stackSem.state a c ffi_t) res s2
    (t1 : labSem.state a c ffi_t),
  Fits m (code s2) ->
  evaluate (Call NONE (inl start) NONE, s1) = (res, s2) /\
  state_rel s1 t1 /\
  loc_to_pc start 0 (labSem.code t1) = SOME (pc t1) /\
  res <> SOME Error /\
  (res <> SOME TimeOut ->
     (exists w, res = SOME (Halt (Word w))) \/
     (exists f, res = SOME (FinalFFI f)) \/
     (exists n, res = SOME (Result (Loc n 0)) /\
        (forall s : stackSem.state a c ffi_t, subspt (code s1) (code s) /\ clock s <> 0 /\ Fits m (code s) ->
           exists t, evaluate (Call NONE (inl n) NONE, s) = (SOME (Halt (Word (n2w 0))), t) /\
                     ffi t = ffi s /\ clock t = clock s - 1 /\ Fits m (code t)))) ->
  exists ck r2 t2, labSem.clock t1 - 1 + ck <= (m+1)*(clock s1-1) + 2*(m+3757) /\
    labSem.evaluate (labSem.set_clock (labSem.clock t1 - 1 + ck) t1) = (r2, t2) /\
    (forall f, res = SOME (FinalFFI f) -> r2 = targetSem.Halt (FFI_outcome f)) /\
    (forall w, res = SOME (Halt w) ->
       r2 = match w with
            | Word w => if bool_decide (w = n2w 0) then targetSem.Halt Success
                        else targetSem.Halt Resource_limit_hit
            | _ => targetSem.Error
            end) /\
    (forall n, res = SOME (Result (Loc n 0)) -> r2 = targetSem.Halt Success) /\
    labSem.ffi t2 = ffi s2 /\
    r2 <> targetSem.Error /\ (res = SOME TimeOut -> r2 = targetSem.TimeOut).
Proof.
  intros m start s1 res s2 t1 Final (He & Hs & Hpc & Hr & Hhyp).
  pose proof He as He0.
  rewrite evaluate_eqn in He. cbn [evaluate_body find_code] in He.
  destruct (lookup start (code s1)) as [prog|] eqn:El; [|injection He as <- <-; congruence].
  replace (negb (bool_decide (@NONE (stackLang.prog a * (N * N)) = NONE))) with false in He
    by (symmetry; apply Bool.negb_false_iff, bool_decide_spec; reflexivity).
  pose proof (sr_clock _ _ Hs) as Hc.
  destruct (clock s1 =? 0) eqn:Ec0.
  { injection He as <- <-. apply N.eqb_eq in Ec0.
    exists 0, targetSem.TimeOut, (labSem.set_clock 0 t1). split; [lia|].
    split; [|split; [intros f E; discriminate|split; [intros w E; discriminate|
            split; [intros n E; discriminate|split; [|split; [discriminate|reflexivity]]]]]].
    - replace (labSem.clock t1 - 1 + 0) with 0 by lia.
      rewrite labSem.evaluate_def. reflexivity.
    - sr_destruct Hs. cbn. exact Hffi. }
  apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
  destruct (evaluate (prog, dec_clock s1)) as [res' s'] eqn:Ep.
  destruct (bad_fun_return res') eqn:Eb; injection He as <- <-; [congruence|].
  destruct (sr_code _ _ _ _ Hs El) as (Hca & pc0 & Hci & Hl0). rewrite Hpc in Hl0. injection Hl0 as <-.
  set (t1' := labSem.set_clock (labSem.clock t1 - 1) t1).
  assert (Hs1 : state_rel (dec_clock s1) t1') by exact (state_rel_dec_clock _ _ Hs).
  assert (Hev1 : EVERY (fun k => IS_SOME (loc_to_pc start k (labSem.code t1'))) ([] ++ [] ++ [0]))
    by (cbn [EVERY app]; change (labSem.code t1') with (labSem.code t1); rewrite Hpc; reflexivity).
  destruct (flatten_cost prog (dec_clock s1) true res' s' start (stack_alloc.next_lab prog 2) [] [] t1'
              (conj Ep (conj Hr (conj Hs1 (conj Hca (conj Hci Hev1))))))
    as (ck & t2 & Cost & Hp).
  pose proof (passed _ _ _ _ _ Ep Final start prog El) as Limit.
  destruct Limit as [Cap Limit]. pose proof (toll_bound start). specialize (Cost m Limit Final).
  cbn [clock dec_clock set_clock] in Cost.
  assert (Regular : labSem.clock t1 - 1 + ck <= (m+1)*(clock s1-1) + 2*(m+3757)) by nia.
  assert (Ht1' : forall K, labSem.set_clock (labSem.clock t1' + K) t1' = labSem.set_clock (labSem.clock t1 - 1 + K) t1)
    by reflexivity.
  destruct res' as [x|]; [|discriminate Eb].
  destruct x as [w|w|k|k|w| |f|]; cbn [halt_view OPTION_MAP result_view] in Hp; try discriminate Eb.
  - (* Result *)
    destruct (Hhyp ltac:(discriminate)) as [[w0 E]|[[f E]|(n & E & Hh)]]; try discriminate.
    injection E as ->.
    destruct Hp as (Hev & _ & _ & _ & _ & _ & Hpre & HA & HB).
    destruct (evaluate_mono _ _ _ _ He0) as [_ Hsub].
    assert (Hck : clock (set_clock (clock s' + 1) s') <> 0) by (cbn; lia).
    destruct (Hh (set_clock (clock s' + 1) s') (conj Hsub (conj Hck Final))) as (tt & Ett & Hfft & _ & Final2).
    rewrite evaluate_eqn in Ett. cbn [evaluate_body find_code] in Ett.
    cbn [code set_clock] in Ett.
    destruct (lookup n (code s')) as [prog'|] eqn:El'; [|discriminate Ett].
    replace (negb (bool_decide (@NONE (stackLang.prog a * (N * N)) = NONE))) with false in Ett
      by (symmetry; apply Bool.negb_false_iff, bool_decide_spec; reflexivity).
    cbn [clock set_clock] in Ett.
    replace (clock s' + 1 =? 0) with false in Ett by (symmetry; apply N.eqb_neq; lia).
    rewrite fix_clock_evaluate in Ett.
    change (dec_clock (set_clock (clock s' + 1) s')) with (set_clock (clock s' + 1 - 1) s') in Ett.
    replace (clock s' + 1 - 1) with (clock s') in Ett by lia. rewrite sset_clock_same in Ett.
    destruct (evaluate (prog', s')) as [r'' s''] eqn:Ep'.
    destruct (bad_fun_return r'') eqn:Eb'; [discriminate Ett|]. injection Ett as -> ->.
    assert (Hsome : IS_SOME (lookup n (code s'))) by (rewrite El'; reflexivity).
    pose proof (HA n Hsome) as Hsome2.
    destruct (loc_to_pc n 0 (labSem.code t2)) as [w2|] eqn:Ew2; [|discriminate Hsome2].
    destruct (HB w2 eq_refl) as [-> Hs2].
    destruct (sr_code _ _ _ _ Hs2 El') as (Hca' & pc0' & Hci' & Hl0'). rewrite Ew2 in Hl0'. injection Hl0' as <-.
    assert (Hne0 : SOME (Halt (Word (n2w 0 : word a))) <> SOME Error) by discriminate.
    assert (Hev2 : EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t2))) ([] ++ [] ++ [0]))
      by (cbn [EVERY app]; rewrite Ew2; reflexivity).
    destruct (flatten_cost prog' s' true (SOME (Halt (Word (n2w 0)))) tt n (stack_alloc.next_lab prog' 2) [] [] t2
                (conj Ep' (conj Hne0 (conj Hs2 (conj Hca' (conj Hci' Hev2))))))
      as (ck' & t3 & Cost2 & Hp').
    pose proof (Final n prog' El') as Limit2. destruct Limit2 as [Cap2 Limit2]. pose proof (toll_bound n). specialize (Cost2 m Limit2 Final2).
    cbn [halt_view halt_word_view] in Hp'. destruct Hp' as [Ev' Hf'].
    exists (ck + ck'), (targetSem.Halt Success), t3. split; [nia|].
    split; [|split; [intros f0 E; discriminate|split; [intros w0 E; discriminate|
            split; [intros n0 _; reflexivity|split; [|split; [discriminate|intros E; discriminate]]]]]].
    + rewrite <- Ht1'. rewrite N.add_assoc, Hev. rewrite Ev'.
      replace (⌜(n2w 0 : word a) = n2w 0⌝) with true by (symmetry; apply bool_decide_spec; reflexivity).
      reflexivity.
    + rewrite Hf'. exact Hfft.
  - (* Exception *)
    destruct (Hhyp ltac:(discriminate)) as [[w0 E]|[[f E]|(n & E & _)]]; discriminate.
  - (* Halt *)
    destruct Hp as [Hev Hf].
    exists ck, (halt_word_view w), t2. split;[exact Regular|]. rewrite <- Ht1'.
    split; [exact Hev|].
    split; [intros f0 E; discriminate|].
    split; [intros w0 E; injection E as <-; destruct w as [w|]; reflexivity|].
    split; [intros n0 E; discriminate|].
    split; [exact Hf|]. split; [|intros E; discriminate].
    destruct (Hhyp ltac:(discriminate)) as [[w0 E]|[[f E]|(n & E & _)]]; try discriminate.
    injection E as ->. cbn. destruct (bool_decide _); discriminate.
  - (* TimeOut *)
    destruct Hp as (Hev & _ & _ & _ & _ & _ & _ & Hf & Hc2).
    exists ck, targetSem.TimeOut, (labSem.set_clock 0 t2). split;[exact Regular|]. rewrite <- Ht1'.
    split.
    + specialize (Hev 0). rewrite N.add_0_r in Hev. rewrite Hev, Hc2. rewrite labSem.evaluate_def. reflexivity.
    + split; [intros f0 E; discriminate|]. split; [intros w0 E; discriminate|].
      split; [intros n0 E; discriminate|]. split; [cbn; exact Hf|]. split; [discriminate|reflexivity].
  - (* FinalFFI *)
    destruct Hp as [Hev Hff].
    exists ck, (targetSem.Halt (FFI_outcome f)), t2. split;[exact Regular|]. rewrite <- Ht1'.
    split; [exact Hev|]. split; [intros f0 E; injection E as ->; reflexivity|].
    split; [intros w0 E; discriminate|]. split; [intros n0 E; discriminate|].
    split; [exact Hff|]. split; [discriminate|intros E; discriminate].
  - (* Error *) exfalso; exact (Hr eq_refl).
Qed.

End Start.
Print Assumptions flatten_call_cost.
