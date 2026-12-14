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
Section FlattenCorrect.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).

Ltac post_split :=
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Definition Charged (x : prog a * stackSem.state a c ffi_t) : Prop :=
  forall (t : bool) r s2 n l cs bs t1,
    evaluate x = (r, s2) -> r <> SOME Error -> state_rel (snd x) t1 ->
    call_args (fst x) (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1) (link_reg t1) ->
    code_installed (pc t1) (append (FST (flatten t (fst x) n l cs bs))) (labSem.code t1) ->
    EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1))) (cs ++ bs ++ [0]) ->
    exists ck t2, Charge (fst x) (snd x) s2 ck /\ fc_post r s2 t1 t2 ck (append (FST (flatten t (fst x) n l cs bs))) n cs bs.

Ltac money_intro :=
  let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
  let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
  intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *; pose proof (evaluate_clock _ _ _ _ He) as StepClock.

Ltac tiny := apply small; [assumption|cbn [units];lia].
Lemma budget_error p s :
  match p with
  | Alloc _ | StoreConsts _ _ _ | Get _ _ | Set_ _ _ | OpCurrHeap _ _ _ | DataBufferWrite _ _
  | StackAlloc _ | StackFree _ | StackStore _ _ | StackStoreAny _ _ | StackLoad _ _
  | StackLoadAny _ _ | StackGetSize _ | StackSetSize _ | BitmapLoad _ _ => True
  | _ => False
  end -> Charged (p, s).
Proof.
  intros Hp. money_intro. destruct (sr_use _ _ Hs) as (Hus & Hust & Hua).
  rewrite evaluate_eqn in He.
  destruct p; try contradiction; cbn [evaluate_body] in He;
    rewrite ?Hus, ?Hust, ?Hua in He; cbn [negb orb andb] in He;
    injection He as <- <-; congruence.
Qed.

Lemma budget_Skip s : Charged (Skip, s).
Proof.
  money_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. injection He as <- <-.
  exists 0, t1. split; [tiny|]. cbn [fc_post halt_view OPTION_MAP]. post_split;
    try reflexivity; try apply isPREFIX_REFL.
  - intros ck1; rewrite N.add_0_r; reflexivity.
  - split; [|exact Hs]. cbn [flatten FST fst]. rewrite append_List. cbn. lia.
Qed.


Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Lemma budget_Halt v s : Charged (stackLang.Halt v, s).
Proof.
  money_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
  destruct (get_var v s) as [w|] eqn:Ev; injection He as <- <-; [|congruence].
  fl_norm Hci. ci_split.
  cbn [call_args] in Hca. apply bool_decide_spec in Hca. subst v.
  exists 1, (labSem.set_clock (labSem.clock t1 + 1) t1). split; [tiny|]. cbn [fc_post halt_view].
  split.
  - rewrite (lev_halt _ (n2w 0) [] 0); [|cbn; lia|eassumption].
    cbn [labSem.regs labSem.set_clock ptr_reg]. unfold get_var in Ev. rewrite (sr_regs _ _ _ _ Hs Ev).
    destruct w as [w|]; cbn [halt_word_view]; [destruct (bool_decide _)|]; reflexivity.
  - sr_destruct Hs. lab_cbn. stk_fields. exact Hffi.
Qed.

Lemma budget_Inst i s : Charged (stackLang.Inst i, s).
Proof.
  money_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
  destruct (inst i s) as [s'|] eqn:Ei; injection He as <- <-; [|congruence].
  fl_norm Hci. ci_split.
  pose proof (inst_correct i s s' t1 (conj Ei Hs)) as Hs'.
  pose proof (sr_failed _ _ Hs') as Hf.
  pose proof (asm_inst_consts i t1) as (Ip & Icd & Ick & Iffi & _ & _ & _ & _ & Iptr & Ilen & Iptr2 & Ilen2 & Ilink).
  exists 1, (inc_pc (asm_inst i t1)). split; [tiny|]. cbn [fc_post halt_view OPTION_MAP]. post_split.
  - intros ck1. rewrite (lev_inst _ i [] 0); [|cbn; lia|eassumption].
    rewrite asm_inst_with_clock. cbn [failed labSem.set_clock]. rewrite Hf.
    rewrite linc_pc_clock. f_equal. cbn [inc_pc set_pc labSem.set_clock labSem.clock]. rewrite Ick.
    f_equal; lia.
  - exact Ilen.
  - exact Iptr.
  - exact Ilen2.
  - exact Iptr2.
  - exact Ilink.
  - cbn [inc_pc set_pc labSem.code]. rewrite Icd. apply isPREFIX_REFL.
  - split.
    + cbn [inc_pc set_pc pc]. rewrite Ip. cbn. lia.
    + sr_destruct Hs'. sr_split; try assumption.
Qed.


Lemma paid_jump (fn : prog a) s t1 r lines n0 cs bs L1 L2 :
  1 <= units fn -> state_rel s t1 ->
  OPTION_MAP (fun w => result_view w n0 cs bs) r = SOME (Vloc L1 L2) -> halt_view r = NONE ->
  (forall K, K <> 0 -> labSem.evaluate (labSem.set_clock K t1) =
     match loc_to_pc L1 L2 (labSem.code t1) with
     | NONE => (targetSem.Error, labSem.set_clock K t1)
     | SOME p => labSem.evaluate (upd_pc p (labSem.dec_clock (labSem.set_clock K t1)))
     end) ->
  exists ck t2, Charge fn s s ck /\ fc_post r s t1 t2 ck lines n0 cs bs.
Proof.
  intros Min Hs Hv Hh Hstep. unfold fc_post. rewrite Hh, Hv.
  destruct (loc_to_pc L1 L2 (labSem.code t1)) as [p|] eqn:El.
  - exists 1, (upd_pc p t1). split; [apply small;[lia|exact Min]|]. post_split; try reflexivity; try apply isPREFIX_REFL.
    + intros ck1. rewrite Hstep by lia. rewrite lupd_pc_clock. f_equal. cbn. f_equal. lia.
    + split; [intros n1 Hn1; exact (sr_code_loc _ _ _ Hs Hn1)|].
      intros w Hw. cbn [upd_pc set_pc labSem.code pc] in Hw |- *. rewrite El in Hw. injection Hw as <-.
      split; [reflexivity|apply state_rel_with_pc, Hs].
  - exists 1, (labSem.set_clock (labSem.clock t1 + 1) t1). split; [apply small;[lia|exact Min]|]. post_split; try reflexivity; try apply isPREFIX_REFL.
    + split; [intros n1 Hn1; exact (sr_code_loc _ _ _ Hs Hn1)|].
      intros w Hw. cbn [labSem.code labSem.set_clock] in Hw. rewrite El in Hw. discriminate.
Qed.

Lemma budget_Return n0 s : Charged (Return n0, s).
Proof.
  money_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
  destruct (get_var n0 s) as [[w|l1 l2]|] eqn:Ev; injection He as <- <-; try congruence.
  fl_norm Hci. ci_split. unfold get_var in Ev. pose proof (sr_regs _ _ _ _ Hs Ev) as Er.
  eapply (paid_jump _ _ _ _ _ _ _ _ l1 l2 ); [cbn [units];lia|exact Hs|reflexivity|reflexivity|].
  intros K HK. rewrite (lev_jumpreg _ n0 [] 0); [|exact HK|eassumption]. cbn [labSem.regs labSem.set_clock].
  rewrite Er. reflexivity.
Qed.

Lemma budget_Raise n0 s : Charged (Raise n0, s).
Proof.
  money_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
  destruct (get_var n0 s) as [[w|l1 l2]|] eqn:Ev; injection He as <- <-; try congruence.
  fl_norm Hci. ci_split. unfold get_var in Ev. pose proof (sr_regs _ _ _ _ Hs Ev) as Er.
  eapply (paid_jump _ _ _ _ _ _ _ _ l1 l2 ); [cbn [units];lia|exact Hs|reflexivity|reflexivity|].
  intros K HK. rewrite (lev_jumpreg _ n0 [] 0); [|exact HK|eassumption]. cbn [labSem.regs labSem.set_clock].
  rewrite Er. reflexivity.
Qed.

Lemma budget_Break k s : Charged (stackLang.Break k, s).
Proof.
  money_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. injection He as <- <-.
  fl_norm Hci. ci_split.
  eapply (paid_jump _ _ _ _ _ _ _ _ n (find_lab k bs) ); [cbn [units];lia|exact Hs|reflexivity|reflexivity|].
  intros K HK. rewrite (lev_jump _ n (find_lab k bs) (n2w 0) [] 0); [|exact HK|eassumption].
  reflexivity.
Qed.

Lemma budget_Continue k s : Charged (stackLang.Continue k, s).
Proof.
  money_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. injection He as <- <-.
  fl_norm Hci.
  exists 0, t1. split; [tiny|]. unfold fc_post. cbn [halt_view OPTION_MAP result_view].
  post_split; try reflexivity; try apply isPREFIX_REFL.
  - intros ck1. rewrite N.add_0_r. reflexivity.
  - split; [exact Hs|exact Hci].
Qed.

Lemma budget_Tick s : Charged (Tick, s).
Proof.
  money_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
  fl_norm Hci. ci_split. pose proof (sr_clock _ _ Hs) as Hc. pose proof (sr_failed _ _ Hs) as Hf.
  destruct (clock s =? 0) eqn:Ec; injection He as <- <-.
  - apply N.eqb_eq in Ec. exists 1, (inc_pc t1). split; [tiny|]. unfold fc_post. cbn [halt_view OPTION_MAP result_view].
    post_split; try reflexivity; try apply isPREFIX_REFL.
    + intros ck1. rewrite (lev_inst _ asm.Skip [] 0); [|cbn; lia|eassumption].
      cbn [asm_inst failed labSem.set_clock]. rewrite Hf. rewrite linc_pc_clock.
      f_equal. cbn. f_equal. lia.
    + split; [|cbn; lia]. sr_destruct Hs. lab_cbn. stk_fields. exact Hffi.
  - apply N.eqb_neq in Ec. exists 0, (inc_pc (labSem.dec_clock t1)). split; [tiny|]. unfold fc_post.
    cbn [halt_view OPTION_MAP]. post_split; try reflexivity; try apply isPREFIX_REFL.
    + intros ck1. rewrite (lev_inst _ asm.Skip [] 0); [|cbn; lia|eassumption].
      cbn [asm_inst failed labSem.set_clock]. rewrite Hf. rewrite linc_pc_clock.
      change (labSem.set_clock (labSem.clock (inc_pc (labSem.dec_clock t1)) + ck1) (inc_pc (labSem.dec_clock t1)))
        with (labSem.set_clock (labSem.clock t1 - 1 + ck1) (inc_pc t1)).
      f_equal. f_equal. lia.
    + split; [cbn; lia|]. apply (state_rel_with_pc (pc t1 + 1)), state_rel_dec_clock, Hs.
Qed.


Lemma budget_LocValue r0 l1 l2 s : Charged (stackLang.LocValue r0 l1 l2, s).
Proof.
  money_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
  destruct (classical_dec _) as [Hlc|]; injection He as <- <-; [|congruence].
  fl_norm Hci. ci_split.
  destruct (loc_check_IMP_loc_to_pc s t1 l1 l2 (conj Hlc Hs)) as [v Hv].
  exists 1, (inc_pc (upd_reg r0 (Loc l1 l2) t1)). split; [tiny|]. unfold fc_post. cbn [halt_view OPTION_MAP].
  post_split; try reflexivity; try apply isPREFIX_REFL.
  - intros ck1. rewrite (lev_locvalue _ r0 l1 l2 (n2w 0) [] 0); [|cbn; lia|eassumption].
    cbn [labSem.code labSem.set_clock]. rewrite Hv, lupd_reg_clock, linc_pc_clock. f_equal. cbn. f_equal. lia.
  - split; [cbn; lia|]. apply (state_rel_with_pc (pc t1 + 1)), set_var_upd_reg, Hs.
Qed.

Lemma lev_cbw t r1 r2 b l0 :
  labSem.clock t <> 0 -> asm_fetch t = SOME (Asm (Cbw r1 r2) b l0) ->
  labSem.evaluate t =
  match read_reg r1 t, read_reg r2 t with
  | Word w1, Word w2 =>
      match buffer_write (labSem.code_buffer t) w1 (w2w w2) with
      | SOME new_cb => labSem.evaluate (inc_pc (labSem.dec_clock (labSem.set_code_buffer new_cb t)))
      | _ => (targetSem.Error, t)
      end
  | _, _ => (targetSem.Error, t)
  end.
Proof. intros Hc Hf. rewrite labSem.evaluate_def, (proj2 (N.eqb_neq _ _) Hc), Hf. reflexivity. Qed.

Lemma budget_CodeBufferWrite r1 r2 s : Charged (CodeBufferWrite r1 r2, s).
Proof.
  money_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. unfold get_var in He.
  destruct (FLOOKUP (regs s) r1) as [[w1|]|] eqn:E1; try (injection He as <- <-; congruence).
  destruct (FLOOKUP (regs s) r2) as [[w2|]|] eqn:E2; try (injection He as <- <-; congruence).
  destruct (buffer_write (code_buffer s) w1 (w2w w2)) as [cb|] eqn:Eb; injection He as <- <-; [|congruence].
  fl_norm Hci. ci_split.
  pose proof (sr_regs _ _ _ _ Hs E1) as R1. pose proof (sr_regs _ _ _ _ Hs E2) as R2.
  exists 1, (inc_pc (labSem.set_code_buffer cb t1)). split; [tiny|]. unfold fc_post. cbn [halt_view OPTION_MAP].
  post_split; try reflexivity; try apply isPREFIX_REFL.
  - intros ck1. rewrite (lev_cbw _ r1 r2 [] 0); [|cbn; lia|eassumption].
    cbn [labSem.regs labSem.set_clock labSem.code_buffer]. rewrite R1, R2.
    replace (labSem.code_buffer t1) with (code_buffer s) by (sr_destruct Hs; exact Hcb).
    rewrite Eb, lset_cb_clock, linc_pc_clock. f_equal. cbn. f_equal. lia.
  - split; [cbn; lia|]. sr_destruct Hs. sr_split; try assumption; reflexivity.
Qed.



End FlattenCorrect.
