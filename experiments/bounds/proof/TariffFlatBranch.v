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
From Candidate Require Import TariffFlatLeaf.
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
Lemma budget_If cmp r1 ri c1 c2 s :
  (forall y, eval_lt y (If cmp r1 ri c1 c2, s) -> Charged y) -> Charged (If cmp r1 ri c1 c2, s).
Proof.
  intros IH. money_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
  destruct (get_var r1 s) as [x|] eqn:Ex; [|injection He as <- <-; congruence].
  destruct (get_var_imm ri s) as [y|] eqn:Ey; [|injection He as <- <-; congruence].
  destruct (wordSem.word_cmp cmp x y) as [b|] eqn:Eb; [|injection He as <- <-; congruence].
  assert (Rx : read_reg r1 t1 = x) by (unfold get_var in Ex; exact (sr_regs _ _ _ _ Hs Ex)).
  assert (Ry : reg_imm ri t1 = y) by exact (state_rel_get_var_imm _ _ _ _ (conj Hs Ey)).
  assert (Ecmp : wordSem.word_cmp cmp (read_reg r1 t1) (reg_imm ri t1) = SOME b) by (rewrite Rx, Ry; exact Eb).
  assert (Encmp : wordSem.word_cmp (negate cmp) (read_reg r1 t1) (reg_imm ri t1) = SOME (negb b))
    by (rewrite word_cmp_negate, Ecmp; reflexivity).
  cbn [call_args] in Hca. apply Bool.andb_true_iff in Hca as [Hca1 Hca2].
  assert (Hlt1 : eval_lt (c1, s) (If cmp r1 ri c1 c2, s)) by (right; cbn [fst snd psize]; split; [reflexivity|lia]).
  assert (Hlt2 : eval_lt (c2, s) (If cmp r1 ri c1 c2, s)) by (right; cbn [fst snd psize]; split; [reflexivity|lia]).
  cbn [fst flatten] in Hci |- *.
  destruct (flatten false c1 n l cs bs) as [xs [nr1 m1]] eqn:F1.
  destruct (flatten false c2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
  assert (IH1 : forall t1', state_rel s t1' -> link_reg t1' = link_reg t1 -> len_reg t1' = len_reg t1 ->
            ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 -> ptr2_reg t1' = ptr2_reg t1 ->
            code_installed (pc t1') (append xs) (labSem.code t1') ->
            EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1'))) (cs ++ bs ++ [0]) ->
            evaluate (c1, s) = (r, s2) ->
            exists ck t2, Charge c1 s s2 ck /\ fc_post r s2 t1' t2 ck (append xs) n cs bs).
  { intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
    destruct (IH _ Hlt1 false r s2 n l cs bs t1' Hev1 Hr Hs'
               ltac:(cbn [fst]; rewrite L1, L2, L3, L4, L5; exact Hca1)
               ltac:(cbn [fst]; rewrite F1; exact Hc') Hv') as (ck & t2 & Billck & Hp).
    cbn [fst] in Hp. rewrite F1 in Hp. eauto. }
  assert (IH2 : forall t1', state_rel s t1' -> link_reg t1' = link_reg t1 -> len_reg t1' = len_reg t1 ->
            ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 -> ptr2_reg t1' = ptr2_reg t1 ->
            code_installed (pc t1') (append ys) (labSem.code t1') ->
            EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1'))) (cs ++ bs ++ [0]) ->
            evaluate (c2, s) = (r, s2) ->
            exists ck t2, Charge c2 s s2 ck /\ fc_post r s2 t1' t2 ck (append ys) n cs bs).
  { intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
    destruct (IH _ Hlt2 false r s2 n m1 cs bs t1' Hev1 Hr Hs'
               ltac:(cbn [fst]; rewrite L1, L2, L3, L4, L5; exact Hca2)
               ltac:(cbn [fst]; rewrite F2; exact Hc') Hv') as (ck & t2 & Billck & Hp).
    cbn [fst] in Hp. rewrite F2 in Hp. eauto. }
  clear IH.
  destruct (is_Skip c1) eqn:S1, (is_Skip c2) eqn:S2; cbn [andb FST fst] in Hci |- *.
  - (* both Skip *)
    apply is_Skip_true in S1, S2; subst c1 c2.
    destruct b; rewrite evaluate_Skip in He; injection He as <- <-;
      exists 0, t1; (split; [tiny|]); rewrite append_List; exact (post_refl _ _ _ _ _ Hs).
  - (* c1 = Skip *)
    apply is_Skip_true in S1; subst c1.
    rewrite ?append_Append, ?append_List in Hci |- *. rewrite <- ?app_assoc in Hci |- *. cbn [app] in Hci |- *.
    ci_split. destruct b.
    + rewrite evaluate_Skip in He; injection He as <- <-.
      exists (1 + 0), (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append ys))) t1). split; [tiny|].
      eapply post_jump_sub.
      * eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
      * apply post_refl, state_rel_with_pc, Hs.
      * len_tac.
    + destruct (IH2 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
                  eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & Billck & Hp).
      exists (1 + ck), t2. split; [intros M W T; cbn [depth units] in W |- *; specialize (Billck M ltac:(lia) T); lia|]. eapply post_jump_sub.
      * eapply jc_not_taken; [eassumption|exact Ecmp].
      * exact Hp.
      * cbn [pc upd_pc set_pc]. len_tac.
  - (* c2 = Skip *)
    apply is_Skip_true in S2; subst c2.
    rewrite ?append_Append, ?append_List in Hci |- *. rewrite <- ?app_assoc in Hci |- *. cbn [app] in Hci |- *.
    ci_split. destruct b.
    + destruct (IH1 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
                  eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & Billck & Hp).
      exists (1 + ck), t2. split; [intros M W T; cbn [depth units] in W |- *; specialize (Billck M ltac:(lia) T); lia|]. eapply post_jump_sub.
      * eapply jc_not_taken; [eassumption|exact Encmp].
      * exact Hp.
      * cbn [pc upd_pc set_pc]. len_tac.
    + rewrite evaluate_Skip in He; injection He as <- <-.
      exists (1 + 0), (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) t1). split; [tiny|].
      eapply post_jump_sub.
      * eapply jc_taken; [eassumption|exact Encmp|]. eassumption.
      * apply post_refl, state_rel_with_pc, Hs.
      * len_tac.
  - (* neither is Skip *)
    pose proof (@no_ret_correct a c ffi_t false c1 n l cs bs) as NR1. rewrite F1 in NR1. cbn [FST SND fst snd] in NR1.
    pose proof (@no_ret_correct a c ffi_t false c2 n m1 cs bs) as NR2. rewrite F2 in NR2. cbn [FST SND fst snd] in NR2.
    destruct nr1; [|destruct nr2]; cbn [FST fst] in Hci |- *;
      rewrite ?append_Append, ?append_List in Hci |- *; rewrite <- ?app_assoc in Hci |- *; cbn [app] in Hci |- *;
      ci_split.
    + (* nr1 *) destruct b.
      * assert (Hrn : r <> NONE) by (intros ->; specialize (NR1 eq_refl s); rewrite He in NR1; discriminate).
        destruct (IH1 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
                    eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & Billck & Hp).
        exists (1 + ck), t2. split; [intros M W T; cbn [depth units] in W |- *; specialize (Billck M ltac:(lia) T); lia|]. eapply post_jump_sub.
        -- eapply jc_not_taken; [eassumption|exact Encmp].
        -- apply (post_lines _ _ _ _ _ (append xs) (append xs ++ Label n m2 0 :: append ys)); [exact Hrn|exact Hp].
        -- cbn [pc upd_pc set_pc]. len_tac.
      * destruct (IH2 (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) t1)
                    (state_rel_with_pc _ _ _ Hs)
                    eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & Billck & Hp).
        exists (1 + ck), t2. split; [intros M W T; cbn [depth units] in W |- *; specialize (Billck M ltac:(lia) T); lia|]. eapply post_jump_sub.
        -- eapply jc_taken; [eassumption|exact Encmp|]. eassumption.
        -- exact Hp.
        -- len_tac.
    + (* nr2 *) destruct b.
      * destruct (IH1 (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append ys))) t1)
                    (state_rel_with_pc _ _ _ Hs)
                    eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & Billck & Hp).
        exists (1 + ck), t2. split; [intros M W T; cbn [depth units] in W |- *; specialize (Billck M ltac:(lia) T); lia|]. eapply post_jump_sub.
        -- eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
        -- exact Hp.
        -- len_tac.
      * assert (Hrn : r <> NONE) by (intros ->; specialize (NR2 eq_refl s); rewrite He in NR2; discriminate).
        destruct (IH2 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
                    eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & Billck & Hp).
        exists (1 + ck), t2. split; [intros M W T; cbn [depth units] in W |- *; specialize (Billck M ltac:(lia) T); lia|]. eapply post_jump_sub.
        -- eapply jc_not_taken; [eassumption|exact Ecmp].
        -- apply (post_lines _ _ _ _ _ (append ys) (append ys ++ Label n m2 0 :: append xs)); [exact Hrn|exact Hp].
        -- cbn [pc upd_pc set_pc]. len_tac.
    + (* general *) destruct b.
      * destruct (IH1 (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append ys)) + 1) t1)
                    (state_rel_with_pc _ _ _ Hs)
                    eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & Billck & Hp).
        exists (1 + ck), t2. split; [intros M W T; cbn [depth units] in W |- *; specialize (Billck M ltac:(lia) T); lia|]. eapply post_jump_sub.
        -- eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
        -- exact Hp.
        -- len_tac.
      * destruct (IH2 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
                    eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & Billck & Hp).
        destruct r as [r'|].
        -- exists (1 + ck), t2. split; [intros M W T; cbn [depth units] in W |- *; specialize (Billck M ltac:(lia) T); lia|]. eapply post_jump_sub.
           ++ eapply jc_not_taken; [eassumption|exact Ecmp].
           ++ apply (post_lines _ _ _ _ _ (append ys) (append ys ++ LabAsm (Jump (Lab n (m2 + 1))) (n2w 0) [] 0 ::
                 Label n m2 0 :: append xs ++ [Label n (m2 + 1) 0])); [discriminate|exact Hp].
           ++ cbn [pc upd_pc set_pc]. len_tac.
        -- pose proof Hp as Hp'. cbn [fc_post halt_view OPTION_MAP] in Hp'.
           destruct Hp' as (_ & _ & _ & _ & _ & _ & Hpre & Hpc & Hs2).
           cbn [pc upd_pc set_pc] in Hpc. cbn [labSem.code upd_pc set_pc] in Hpre.
           match goal with
           | Hj : asm_fetch_aux _ _ = SOME (LabAsm (Jump (Lab n (m2 + 1))) _ _ _),
             Hl : loc_to_pc n (m2 + 1) _ = SOME ?E |- _ =>
               pose proof (afa_isPREFIX _ _ _ _ (conj Hj Hpre)) as Hj';
               pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hl Hpre)) as Hl';
               exists (1 + (ck + (1 + 0))), (upd_pc E t2)
           end. split; [intros M W T; cbn [depth units] in W |- *; specialize (Billck M ltac:(lia) T); lia|].
           set (JT := LabAsm (Jump (Lab n (m2 + 1))) (n2w 0) [] 0 :: Label n m2 0 ::
                        append xs ++ [Label n (m2 + 1) 0]).
           eapply (post_jump_sub _ _ _ _ _ _ (append ys ++ JT)).
           ++ eapply jc_not_taken; [eassumption|exact Ecmp].
           ++ eapply (post_trans _ _ _ _ _ _ _ _ (append ys) JT (append ys ++ JT)); [exact Hp| |].
              ** eapply (post_jump_sub _ _ _ _ _ _ [] JT).
                 --- eapply jump_taken; [|exact Hl']. unfold asm_fetch. rewrite Hpc. exact Hj'.
                 --- apply post_refl, state_rel_with_pc, Hs2.
                 --- rewrite Hpc. subst JT. len_tac.
              ** rewrite LENGTH_FILTER_app. reflexivity.
           ++ subst JT. cbn [pc upd_pc set_pc]. len_tac.
Qed.



End FlattenCorrect.
