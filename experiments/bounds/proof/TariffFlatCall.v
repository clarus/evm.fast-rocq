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
From Candidate Require Import TariffFlatLeaf TariffFlatJump.
Section FlattenCorrect.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.
Ltac len_tac :=
  timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
                                rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
  cbn [pc upd_pc set_pc labSem.code FST fst];
  match goal with
  | |- code_installed ?P ?L ?C =>
      match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
  end.

Ltac post_split :=
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac money_intro :=
  let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
  let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
  intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *; pose proof (evaluate_clock _ _ _ _ He) as StepClock.

Ltac tiny := apply small; [assumption|cbn [units];lia].
Lemma budget_Call_none dest handler s :
  (forall y, eval_lt y (Call NONE dest handler, s) -> Charged y) -> Charged (Call NONE dest handler, s).
Proof.
  intros IH. money_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
  destruct (find_code dest (regs s) (code s)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
  destruct handler as [h|]; cbn [negb bool_decide decide option_eq_dec] in He.
  { replace (negb (bool_decide (SOME h = NONE))) with true in He
      by (symmetry; apply Bool.negb_true_iff; destruct (bool_decide _) eqn:X; [apply bool_decide_spec in X; discriminate|reflexivity]).
    injection He as <- <-; congruence. }
  replace (negb (bool_decide (@NONE (prog a * (N * N)) = NONE))) with false in He
    by (symmetry; apply Bool.negb_false_iff, bool_decide_spec; reflexivity).
  pose proof (sr_clock _ _ Hs) as Hc.
  fl_norm Hci. ci_split.
  destruct (clock s =? 0) eqn:Ec0.
  - injection He as <- <-. apply N.eqb_eq in Ec0. exists 0, t1. split; [tiny|].
    cbn [fc_post halt_view OPTION_MAP result_view]. post_split; try reflexivity; try apply isPREFIX_REFL.
    + intros ck1; rewrite N.add_0_r; reflexivity.
    + split; [|lia]. sr_destruct Hs. lab_cbn. stk_fields. exact Hffi.
  - apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
    destruct (evaluate (prog0, dec_clock s)) as [res s'] eqn:Ep.
    destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
    destruct (call_jump s t1 dest (regs s) prog0 Hs ltac:(lia) (fun _ _ => eq_refl) Ef ltac:(eassumption))
      as (loc & pc0 & El & Hl & Hstep).
    destruct (via _ _ _ _ Ef El) as (to_&FitsDest&Enough).
    destruct (sr_code _ _ _ _ Hs El) as (Hca0 & pc0' & Hcp0 & Hl0). rewrite Hl in Hl0. injection Hl0 as <-.
    assert (Hlt : eval_lt (prog0, dec_clock s) (Call NONE dest NONE, s)) by (left; cbn [snd clock dec_clock set_clock]; lia).
    set (t1' := upd_pc pc0 (labSem.dec_clock t1)).
    eapply (charged_tail _ _ _ _ t1 t1' 0 _ (append (FST (flatten true prog0 loc (stack_alloc.next_lab prog0 2) [] [])))
             _ _ _ loc [] [] Eb); try reflexivity; try apply isPREFIX_REFL.
    + intros K. rewrite N.add_0_r. apply Hstep.
    + eapply pay_transfer; [exact (IH _ Hlt true res s' loc (stack_alloc.next_lab prog0 2) [] [] t1' Ep Hr
               ltac:(subst t1'; apply state_rel_with_pc, state_rel_dec_clock, Hs) Hca0 Hcp0
               ltac:(subst t1'; cbn; rewrite Hl; reflexivity))|intros amount Bill; eapply tail_pay; [exact Ec0|reflexivity|exact FitsDest|exact Ep|cbn [units];lia|exact Bill]].
Qed.


Lemma budget_Call_some ret_handler lr l1 l2 dest handler s :
  (forall y, eval_lt y (Call (SOME (ret_handler, (lr, (l1, l2)))) dest handler, s) -> Charged y) ->
  Charged (Call (SOME (ret_handler, (lr, (l1, l2)))) dest handler, s).
Proof.
  intros IH. money_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
  destruct (find_code dest (regs s \\ lr) (code s)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
  pose proof (sr_clock _ _ Hs) as Hc.
  cbn [call_args] in Hca. apply Bool.andb_true_iff in Hca as [Hca Hcah].
  apply Bool.andb_true_iff in Hca as [Hcar Hlr]. apply bool_decide_spec in Hlr. subst lr.
  cbn [fst flatten] in Hci |- *.
  destruct (flatten false ret_handler n l cs bs) as [xs [nr1 m1]] eqn:F1.
  assert (Hci_pre : True -> code_installed (pc t1)
            ([LabAsm (labLang.LocValue (link_reg t1) (Lab l1 l2)) (n2w 0) [] 0; compile_jump dest; Label l1 l2 0]
             ++ append xs) (labSem.code t1)).
  { intros _. destruct handler as [[p2 [k1 k2]]|].
    - destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]]. cbn [FST fst] in Hci.
      rewrite !append_Append, !append_List in Hci. apply code_installed_append_imp in Hci as [Hci _].
      exact Hci.
    - cbn [FST fst] in Hci. rewrite !append_Append, !append_List in Hci. exact Hci. }
  pose proof (Hci_pre Logic.I) as Hcp. cbn [app] in Hcp. rename Hci into HciAll. revert HciAll. ci_split. intros HciAll.
  destruct (clock s =? 0) eqn:Ec0.
  { injection He as <- <-. apply N.eqb_eq in Ec0. exists 0, t1. split; [tiny|].
    cbn [fc_post halt_view OPTION_MAP result_view]. post_split; try reflexivity; try apply isPREFIX_REFL.
    + intros ck1; rewrite N.add_0_r; reflexivity.
    + split; [|lia]. sr_destruct Hs. lab_cbn. stk_fields. exact Hffi. }
  apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
  set (s' := set_var (link_reg t1) (Loc l1 l2) s).
  set (ta := inc_pc (upd_reg (link_reg t1) (Loc l1 l2) t1)).
  assert (Hsa : state_rel s' ta) by (apply (state_rel_with_pc (pc t1 + 1)), set_var_upd_reg, Hs).
  assert (Ef' : find_code dest (regs s') (code s') = SOME prog0).
  { destruct dest as [d|rr]; [exact Ef|]. cbn [find_code] in Ef |- *. rewrite DOMSUB_FLOOKUP_THM in Ef.
    destruct (decide (link_reg t1 = rr)) as [E|Hne]; [discriminate Ef|].
    subst s'. unfold set_var. cbn [regs set_regs code]. rewrite FLOOKUP_UPDATE.
    destruct (decide (link_reg t1 = rr)); [contradiction|exact Ef]. }
  match goal with Hl : loc_to_pc l1 l2 (labSem.code t1) = SOME ?P |- _ => rename Hl into Hll end.
  destruct (call_jump s' ta dest (regs s') prog0 Hsa ltac:(subst ta; cbn; lia) (fun _ _ => eq_refl) Ef'
              ltac:(subst ta; cbn [pc inc_pc set_pc upd_reg labSem.set_regs labSem.code]; eassumption))
    as (loc & pc0 & El & Hl0 & Hstep).
  assert (Hl0t : loc_to_pc loc 0 (labSem.code t1) = SOME pc0) by exact Hl0.
  set (t1' := upd_pc pc0 (labSem.dec_clock ta)).
  assert (Hpre_sim : forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + 1 + K) t1) =
                               labSem.evaluate (labSem.set_clock (labSem.clock t1' + K) t1')).
  { intros K. rewrite (lev_locvalue _ (link_reg t1) l1 l2 (n2w 0) [] 0); [|cbn; lia|eassumption].
    cbn [labSem.code labSem.set_clock]. rewrite Hll, lupd_reg_clock, linc_pc_clock.
    replace (labSem.clock t1 + 1 + K - 1) with (labSem.clock ta + K) by (subst ta; cbn; lia).
    exact (Hstep K). }
  assert (Hs1' : state_rel (dec_clock s') t1') by (apply state_rel_with_pc, state_rel_dec_clock, Hsa).
  destruct (via _ _ _ _ Ef' El) as (to_&FitsDest&Enough).
  destruct (sr_code _ _ _ _ Hsa El) as (Hca0 & pc0' & Hcp0 & Hl0'). rewrite Hl0 in Hl0'. injection Hl0' as <-.
  destruct (evaluate (prog0, dec_clock s')) as [res sP] eqn:Ep.
  assert (Hclt : clock (dec_clock s') < clock s) by (subst s'; cbn; lia).
  assert (HltP : eval_lt (prog0, dec_clock s') (Call (SOME (ret_handler, (link_reg t1, (l1, l2)))) dest handler, s))
    by (left; exact Hclt).
  assert (HPa : res <> SOME Error -> exists ck t2, Charge prog0 (dec_clock s') sP ck /\ fc_post res sP t1' t2 ck
            (append (FST (flatten true prog0 loc (stack_alloc.next_lab prog0 2) [] []))) loc [] []).
  { intros Hre. exact (IH _ HltP true res sP loc (stack_alloc.next_lab prog0 2) [] [] t1' Ep Hre Hs1'
      ltac:(subst t1' ta; exact Hca0) ltac:(subst t1' ta; exact Hcp0)
      ltac:(subst t1' ta; cbn; rewrite Hl0t; reflexivity)). }
  pose proof (evaluate_clock prog0 (dec_clock s') res sP Ep) as HcP.
  assert (T : len_reg t1' = len_reg t1 /\ ptr_reg t1' = ptr_reg t1 /\ len2_reg t1' = len2_reg t1 /\
              ptr2_reg t1' = ptr2_reg t1 /\ link_reg t1' = link_reg t1 /\ labSem.code t1' = labSem.code t1)
    by (subst t1' ta; repeat split).
  destruct T as (T1 & T2 & T3 & T4 & T5 & T6).
  (* the facts about the handler part of the code *)
  assert (Hhd : forall p2 k1 k2 ys nr2 m2, handler = SOME (p2, (k1, k2)) ->
            flatten false p2 n m1 cs bs = (ys, (nr2, m2)) ->
            asm_fetch_aux (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) (labSem.code t1) =
              SOME (LabAsm (Jump (Lab n m2)) (n2w 0) [] 0) /\
            loc_to_pc k1 k2 (labSem.code t1) =
              SOME (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1) /\
            code_installed (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1)
              (append ys) (labSem.code t1) /\
            loc_to_pc n m2 (labSem.code t1) =
              SOME (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1 +
                    LENGTH (FILTER (negb ∘ is_Label) (append ys)))).
  { intros p2 k1 k2 ys nr2 m2 -> F2. clear -HciAll F2. rewrite F2 in HciAll. cbn [FST fst] in HciAll.
    rewrite ?append_Append, ?append_List in HciAll. rewrite <- ?app_assoc in HciAll. cbn [app] in HciAll.
    ci_split. repeat split; assumption. }
  change (evaluate (prog0, dec_clock (set_var (link_reg t1) (Loc l1 l2) s))) with (evaluate (prog0, dec_clock s')) in He.
  rewrite Ep in He. cbn beta iota zeta in He.
  assert (HltR : forall p', eval_lt (p', sP) (Call (SOME (ret_handler, (link_reg t1, (l1, l2)))) dest handler, s))
    by (intros p'; left; cbn [snd]; lia).
  destruct res as [x|]; [|injection He as <- <-; congruence].
  destruct x as [w|w|k|k|w| |f|].
  - (* Result *)
    destruct (negb (bool_decide (w = Loc l1 l2))) eqn:Ew; [injection He as <- <-; congruence|].
    apply Bool.negb_false_iff, bool_decide_spec in Ew. subst w.
    destruct (HPa ltac:(discriminate)) as (ckP & tP & BillckP & HpP).
    cbn [fc_post halt_view OPTION_MAP result_view] in HpP.
    destruct HpP as (HevP & P1 & P2 & P3 & P4 & P5 & HpreP & _ & HwP).
    rewrite T6 in HpreP. rewrite T1 in P1. rewrite T2 in P2. rewrite T3 in P3. rewrite T4 in P4. rewrite T5 in P5.
    pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hll HpreP)) as HllP.
    destruct (HwP _ HllP) as [HpcP HsP].
    assert (HsimP : forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + (1 + ckP) + K) t1) =
                              labSem.evaluate (labSem.set_clock (labSem.clock tP + K) tP)).
    { intros K. replace (labSem.clock t1 + (1 + ckP) + K) with (labSem.clock t1 + 1 + (ckP + K)) by lia.
      rewrite Hpre_sim, N.add_assoc. apply HevP. }
    destruct (IH _ (HltR ret_handler) false r s2 n l cs bs tP He Hr HsP
                ltac:(cbn [fst]; rewrite P1, P2, P3, P4, P5; exact Hcar)
                ltac:(cbn [fst]; rewrite F1; cbn [FST fst]; rewrite <- HpcP;
                      exact (code_installed_isPREFIX _ _ _ _ (conj H1 HpreP)))
                (every_is_some_loc_to_pc_prefix _ _ _ _ (conj Hev HpreP))) as (ckR & tR & BillckR & HpR).
    cbn [fst] in HpR. rewrite F1 in HpR. cbn [FST fst] in HpR.
    destruct handler as [[p2 [k1 k2]]|].
    + destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
      destruct (Hhd p2 k1 k2 ys nr2 m2 eq_refl F2) as (Hj & Hlk & Hcy & Hlm).
      cbn [FST fst]. rewrite ?append_Append, ?append_List. rewrite <- ?app_assoc. cbn [app].
      set (TAIL := LabAsm (Jump (Lab n m2)) (n2w 0) [] 0 :: Label k1 k2 0 :: append ys ++ [Label n m2 0]).
      destruct r as [r'|].
      * exists ((1 + ckP) + ckR), tR. split; [eapply (nested_pay _ _ _ s'); [exact Ec0|reflexivity|exact FitsDest|exact Ep|exact He|cbn [units];lia|cbn [depth];lia|exact BillckP|exact BillckR]|].
        apply (post_step _ _ t1 tP _ _ (1 + ckP) _ (append xs ++ TAIL) _ _ _ HsimP); try congruence; try exact HpreP.
        -- apply (post_lines _ _ _ _ _ (append xs)); [discriminate|exact HpR].
        -- rewrite <- HpcP. subst TAIL. len_tac.
      * pose proof HpR as HpR'. cbn [fc_post halt_view OPTION_MAP] in HpR'.
        destruct HpR' as (_ & _ & _ & _ & _ & _ & HpreR & HpcR & HsR).
        pose proof (isPREFIX_trans' _ _ _ HpreP HpreR) as Hpre1R.
        pose proof (afa_isPREFIX _ _ _ _ (conj Hj Hpre1R)) as Hj'.
        pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hlm Hpre1R)) as Hlm'.
        exists ((1 + ckP) + (ckR + (1 + 0))),
          (upd_pc (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1 +
                   LENGTH (FILTER (negb ∘ is_Label) (append ys))) tR). split.
        { replace (1+ckP+(ckR+(1+0))) with (2+ckP+ckR) by lia. eapply (nested_pay _ _ _ s'); [exact Ec0|reflexivity|exact FitsDest|exact Ep|exact He|cbn [units];lia|cbn [depth];lia|exact BillckP|exact BillckR]. }
        apply (post_step _ _ t1 tP _ _ (1 + ckP) _ (append xs ++ TAIL) _ _ _ HsimP); try congruence; try exact HpreP.
        -- eapply (post_trans _ _ _ _ _ _ _ _ (append xs) TAIL (append xs ++ TAIL)); [exact HpR| |].
           ++ eapply (post_jump_sub _ _ _ _ _ _ [] TAIL).
              ** eapply jump_taken; [|exact Hlm']. unfold asm_fetch. rewrite HpcR, <- HpcP. exact Hj'.
              ** apply post_refl, state_rel_with_pc, HsR.
              ** rewrite HpcR, <- HpcP. subst TAIL. len_tac.
           ++ rewrite LENGTH_FILTER_app. reflexivity.
        -- rewrite <- HpcP. len_tac.
    + exists ((1 + ckP) + ckR), tR. split; [eapply (nested_pay _ _ _ s'); [exact Ec0|reflexivity|exact FitsDest|exact Ep|exact He|cbn [units];lia|cbn [depth];lia|exact BillckP|exact BillckR]|]. cbn [FST fst]. rewrite ?append_Append, ?append_List. cbn [app].
      apply (post_step _ _ t1 tP _ _ (1 + ckP) _ (append xs) _ _ _ HsimP HpR); try congruence; try exact HpreP.
      * rewrite <- HpcP. len_tac.
  - (* Exception *)
    destruct handler as [[p2 [k1 k2]]|].
    + destruct (negb (bool_decide (w = Loc k1 k2))) eqn:Ew; [injection He as <- <-; congruence|].
      apply Bool.negb_false_iff, bool_decide_spec in Ew. subst w.
      destruct (HPa ltac:(discriminate)) as (ckP & tP & BillckP & HpP).
      cbn [fc_post halt_view OPTION_MAP result_view] in HpP.
      destruct HpP as (HevP & P1 & P2 & P3 & P4 & P5 & HpreP & _ & HwP).
      rewrite T6 in HpreP. rewrite T1 in P1. rewrite T2 in P2. rewrite T3 in P3. rewrite T4 in P4. rewrite T5 in P5.
      destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
      destruct (Hhd p2 k1 k2 ys nr2 m2 eq_refl F2) as (Hj & Hlk & Hcy & Hlm).
      pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hlk HpreP)) as HlkP.
      destruct (HwP _ HlkP) as [HpcP HsP].
      assert (HsimP : forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + (1 + ckP) + K) t1) =
                                labSem.evaluate (labSem.set_clock (labSem.clock tP + K) tP)).
      { intros K. replace (labSem.clock t1 + (1 + ckP) + K) with (labSem.clock t1 + 1 + (ckP + K)) by lia.
        rewrite Hpre_sim, N.add_assoc. apply HevP. }
      cbn [call_args] in Hcah.
      destruct (IH _ (HltR p2) false r s2 n m1 cs bs tP He Hr HsP
                  ltac:(cbn [fst]; rewrite P1, P2, P3, P4, P5; exact Hcah)
                  ltac:(cbn [fst]; rewrite F2; cbn [FST fst]; rewrite <- HpcP;
                        exact (code_installed_isPREFIX _ _ _ _ (conj Hcy HpreP)))
                  (every_is_some_loc_to_pc_prefix _ _ _ _ (conj Hev HpreP))) as (ckH & tH & BillckH & HpH).
      cbn [fst] in HpH. rewrite F2 in HpH. cbn [FST fst] in HpH.
      exists ((1 + ckP) + ckH), tH. split; [eapply (nested_pay _ _ _ s'); [exact Ec0|reflexivity|exact FitsDest|exact Ep|exact He|cbn [units];lia|cbn [depth];lia|exact BillckP|exact BillckH]|]. cbn [FST fst].
      rewrite ?append_Append, ?append_List. rewrite <- ?app_assoc. cbn [app].
      apply (post_step _ _ t1 tP _ _ (1 + ckP) _ (append ys) _ _ _ HsimP HpH); try congruence; try exact HpreP.
      * rewrite <- HpcP. len_tac.
    + injection He as <- <-.
      eapply (charged_tail _ _ _ _ t1 t1' 1 _ (append (FST (flatten true prog0 loc (stack_alloc.next_lab prog0 2) [] []))) _ _ _ loc [] []); [reflexivity|exact Hpre_sim| | | | | | |];
        try congruence; [rewrite T6; apply isPREFIX_REFL|eapply pay_transfer; [exact (HPa ltac:(discriminate))|intros amount Bill; eapply (tail_pay _ _ _ s'); [exact Ec0|reflexivity|exact FitsDest|exact Ep|cbn [units];lia|exact Bill]]].
  - injection He as <- <-; congruence.
  - injection He as <- <-; congruence.
  - injection He as <- <-.
    eapply (charged_tail _ _ _ _ t1 t1' 1 _ (append (FST (flatten true prog0 loc (stack_alloc.next_lab prog0 2) [] []))) _ _ _ loc [] []); [reflexivity|exact Hpre_sim| | | | | | |];
      try congruence; [rewrite T6; apply isPREFIX_REFL|eapply pay_transfer; [exact (HPa ltac:(discriminate))|intros amount Bill; eapply (tail_pay _ _ _ s'); [exact Ec0|reflexivity|exact FitsDest|exact Ep|cbn [units];lia|exact Bill]]].
  - injection He as <- <-.
    eapply (charged_tail _ _ _ _ t1 t1' 1 _ (append (FST (flatten true prog0 loc (stack_alloc.next_lab prog0 2) [] []))) _ _ _ loc [] []); [reflexivity|exact Hpre_sim| | | | | | |];
      try congruence; [rewrite T6; apply isPREFIX_REFL|eapply pay_transfer; [exact (HPa ltac:(discriminate))|intros amount Bill; eapply (tail_pay _ _ _ s'); [exact Ec0|reflexivity|exact FitsDest|exact Ep|cbn [units];lia|exact Bill]]].
  - injection He as <- <-.
    eapply (charged_tail _ _ _ _ t1 t1' 1 _ (append (FST (flatten true prog0 loc (stack_alloc.next_lab prog0 2) [] []))) _ _ _ loc [] []); [reflexivity|exact Hpre_sim| | | | | | |];
      try congruence; [rewrite T6; apply isPREFIX_REFL|eapply pay_transfer; [exact (HPa ltac:(discriminate))|intros amount Bill; eapply (tail_pay _ _ _ s'); [exact Ec0|reflexivity|exact FitsDest|exact Ep|cbn [units];lia|exact Bill]]].
  - injection He as <- <-; congruence.
Qed.



End FlattenCorrect.
