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
Lemma charged_tail (s : stackSem.state a c ffi_t) (p : prog a) res s' t1 t1' ck0 (L L' : list (line a)) n cs bs n' cs' bs' :
  bad_fun_return res = false ->
  (forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + ck0 + K) t1) =
             labSem.evaluate (labSem.set_clock (labSem.clock t1' + K) t1')) ->
  len_reg t1' = len_reg t1 -> ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 ->
  ptr2_reg t1' = ptr2_reg t1 -> link_reg t1' = link_reg t1 ->
  isPREFIX (labSem.code t1) (labSem.code t1') ->
  (exists ck t2, Charge p s s' (ck0 + ck) /\ fc_post res s' t1' t2 ck L' n' cs' bs') ->
  exists ck t2, Charge p s s' ck /\ fc_post res s' t1 t2 ck L n cs bs.
Proof.
  intros Hb Hstep E1 E2 E3 E4 E5 Hpre (ck & t2 & Bound & Hp).
  destruct res as [x|]; [|discriminate Hb].
  assert (Hv : forall nn cc bb, result_view x nn cc bb = result_view x n' cs' bs')
    by (destruct x; try discriminate Hb; reflexivity).
  exists (ck0 + ck), t2. split; [exact Bound|]. unfold fc_post in *. destruct (halt_view (SOME x)) as [res|].
  - destruct Hp as [Hev Hffi]. split; [|exact Hffi].
    replace (labSem.clock t1 + (ck0 + ck)) with (labSem.clock t1 + ck0 + ck) by lia.
    rewrite Hstep. exact Hev.
  - cbn [OPTION_MAP] in *. rewrite Hv. destruct Hp as (Hev & F1 & F2 & F3 & F4 & F5 & Hpre' & Hm).
    post_split; try congruence; try exact Hm.
    + intros ck1. replace (labSem.clock t1 + (ck0 + ck) + ck1) with (labSem.clock t1 + ck0 + (ck + ck1)) by lia.
      rewrite Hstep, N.add_assoc. apply Hev.
    + exact (isPREFIX_trans' _ _ _ Hpre Hpre').
Qed.


Lemma pay_transfer p (s : stackSem.state a c ffi_t) s' offset q u
 (P : N -> labSem.state a c ffi_t -> Prop) :
 (exists k t, Charge q u s' k /\ P k t) ->
 (forall k, Charge q u s' k -> Charge p s s' (offset+k)) ->
 exists k t, Charge p s s' (offset+k) /\ P k t.
Proof. intros (k&t&H&G) A. exists k,t;auto. Qed.
Lemma budget_JumpLower r1 r2 dest s :
  (forall y, eval_lt y (JumpLower r1 r2 dest, s) -> Charged y) -> Charged (JumpLower r1 r2 dest, s).
Proof.
  intros IH. money_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. unfold get_var in He.
  destruct (FLOOKUP (regs s) r1) as [[x|]|] eqn:E1; try (injection He as <- <-; congruence).
  destruct (FLOOKUP (regs s) r2) as [[y|]|] eqn:E2; try (injection He as <- <-; congruence).
  pose proof (sr_regs _ _ _ _ Hs E1) as R1. pose proof (sr_regs _ _ _ _ Hs E2) as R2.
  fl_norm Hci. ci_split.
  destruct (asm.word_cmp Lower x y) eqn:Elw.
  - cbn [find_code] in He. destruct (lookup dest (code s)) as [prog0|] eqn:El; [|injection He as <- <-; congruence].
    pose proof (sr_clock _ _ Hs) as Hc.
    destruct (clock s =? 0) eqn:Ec0.
    + injection He as <- <-. apply N.eqb_eq in Ec0. exists 0, t1. split; [tiny|].
      cbn [fc_post halt_view OPTION_MAP result_view]. post_split; try reflexivity; try apply isPREFIX_REFL.
      * intros ck1; rewrite N.add_0_r; reflexivity.
      * split; [|lia]. sr_destruct Hs. lab_cbn. stk_fields. exact Hffi.
    + apply N.eqb_neq in Ec0.
      destruct (evaluate (prog0, dec_clock s)) as [res s'] eqn:Ep.
      destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
      destruct (sr_code _ _ _ _ Hs El) as (Hca0 & pc0 & Hcp0 & Hl0).
      assert (Hlt : eval_lt (prog0, dec_clock s) (JumpLower r1 r2 dest, s)) by (left; cbn [snd clock dec_clock set_clock]; lia).
      set (t1' := upd_pc pc0 (labSem.dec_clock t1)).
      eapply (charged_tail _ _ _ _ t1 t1' 0 _ (append (FST (flatten true prog0 dest (stack_alloc.next_lab prog0 2) [] [])))
               _ _ _ dest [] [] Eb); try reflexivity; try apply isPREFIX_REFL.
      * intros K. rewrite N.add_0_r. subst t1'.
        apply (jc_taken0 _ Lower r1 (Reg r2) dest 0 (n2w 0) [] 0); [lia|eassumption| |exact Hl0].
        cbn [reg_imm]. rewrite R1, R2, word_cmp_Word, Elw. reflexivity.
      * eapply pay_transfer; [exact (IH _ Hlt true res s' dest (stack_alloc.next_lab prog0 2) [] [] t1' Ep Hr
                 ltac:(subst t1'; apply state_rel_with_pc, state_rel_dec_clock, Hs) Hca0 Hcp0
                 ltac:(subst t1'; cbn; rewrite Hl0; reflexivity))|intros amount Bill; eapply tail_pay; [exact Ec0|reflexivity|exact El|exact Ep|cbn [units];lia|exact Bill]].
  - injection He as <- <-.
    exists (1 + 0), (upd_pc (pc t1 + 1) t1). split; [tiny|]. eapply post_jump_sub.
    + eapply jc_not_taken; [eassumption|]. cbn [reg_imm]. rewrite R1, R2, word_cmp_Word, Elw. reflexivity.
    + apply post_refl, state_rel_with_pc, Hs.
    + cbn. lia.
Qed.


Lemma budget_RawCall dest s :
  (forall y, eval_lt y (RawCall dest, s) -> Charged y) -> Charged (RawCall dest, s).
Proof.
  intros IH. money_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
  destruct (lookup dest (code s)) as [prog0|] eqn:El; [|injection He as <- <-; congruence].
  destruct prog0 as [| | | | | | p1 body | | | | | | | | | | | | | | | | | | | | | | | | | | | ];
    cbn [dest_Seq] in He; try (injection He as <- <-; congruence).
  pose proof (sr_clock _ _ Hs) as Hc.
  fl_norm Hci. ci_split.
  destruct (clock s =? 0) eqn:Ec0.
  - injection He as <- <-. apply N.eqb_eq in Ec0. exists 0, t1. split; [tiny|].
    cbn [fc_post halt_view OPTION_MAP result_view]. post_split; try reflexivity; try apply isPREFIX_REFL.
    + intros ck1; rewrite N.add_0_r; reflexivity.
    + split; [|lia]. sr_destruct Hs. lab_cbn. stk_fields. exact Hffi.
  - apply N.eqb_neq in Ec0.
    destruct (evaluate (body, dec_clock s)) as [res s'] eqn:Ep.
    destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
    destruct (sr_code _ _ _ _ Hs El) as (Hca0 & pc0 & Hcp0 & Hl0).
    cbn [call_args] in Hca0. apply Bool.andb_true_iff in Hca0 as [_ Hcab].
    cbn [flatten] in Hcp0.
    destruct (flatten false p1 dest (stack_alloc.next_lab (Seq p1 body) 2) [] []) as [xs [nr1 m1]] eqn:F1.
    destruct (flatten false body dest m1 [] []) as [ys [nr2 m2]] eqn:F2.
    cbn [FST fst] in Hcp0. rewrite ?append_Append, ?append_List in Hcp0.
    rewrite <- ?app_assoc in Hcp0. cbn [app] in Hcp0.
    apply code_installed_append_imp in Hcp0 as [_ Hcp0]. cbn [code_installed is_Label] in Hcp0.
    destruct Hcp0 as [Hl1 Hcy].
    assert (Hlt : eval_lt (body, dec_clock s) (RawCall dest, s)) by (left; cbn [snd clock dec_clock set_clock]; lia).
    set (P1 := pc0 + LENGTH (FILTER (negb ∘ is_Label) (append xs))).
    set (t1' := upd_pc P1 (labSem.dec_clock t1)).
    eapply (charged_tail _ _ _ _ t1 t1' 0 _ (append ys) _ _ _ dest [] [] Eb); try reflexivity; try apply isPREFIX_REFL.
    + intros K. rewrite N.add_0_r. subst t1'.
      apply (jump_taken0 _ dest 1 (n2w 0) [] 0); [lia|eassumption|exact Hl1].
    + destruct (IH _ Hlt false res s' dest m1 [] [] t1' Ep Hr
                 ltac:(subst t1'; apply state_rel_with_pc, state_rel_dec_clock, Hs) Hcab
                 ltac:(cbn [fst]; rewrite F2; exact Hcy)
                 ltac:(subst t1'; cbn; rewrite Hl0; reflexivity)) as (ck & t2 & Billck & Hp).
      cbn [fst] in Hp. rewrite F2 in Hp. exists ck,t2. split; [|exact Hp].
      intros M U T. pose proof (passed _ _ _ _ _ Ep T dest _ El) as W.
      destruct W as [Price W]. cbn [units depth] in W,Price. specialize (Billck M ltac:(cbn [fst];lia) T).
      cbn [fst snd clock dec_clock set_clock] in Billck. cbn [units]. nia.
Qed.



End FlattenCorrect.
