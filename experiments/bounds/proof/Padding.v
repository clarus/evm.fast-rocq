(** Quantitative adaptation of Galette lab_to_targetProof/basic.v at the pinned revision. See lab.py. *)
From Galette Require Import Base Classical.
From Stdlib Require Import Setoid.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.relation Require Import relation.
From Galette.HOL.src.finite_maps Require Import alist sptree.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.semantics.proofs Require Import evaluateProps.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmSem asmProps.
From Galette.cakeml.compiler.backend Require Import labLang lab_to_target.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.semantics Require wordSem backendProps.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem targetProps.
From Galette.cakeml.compiler.backend.semantics Require Import labSem labProps.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray).
Import backendProps (restrict_nonzero).
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require Import basic.
From Candidate Require Import Lift.
Open Scope N_scope.
Section Measures.
Context {a : N} {B C Ffi : Type}.
Definition wordsOf (t : asmProps.target a B C) (i : asm.asm a) :=
 (LENGTH (encode (asmProps.config t) i) / 4)%N.
Definition fit (t : asmProps.target a B C) := cost_encoder (wordsOf t) t.
Definition control (i : asm.asm a) : N :=
 match i with asm.Jump _ => 5 | _ => 6 end.
Definition prices_ok (t : asmProps.target a B C) :=
 forall i, match i with Inst _ => True | _ => wordsOf t i <= control i end.
Definition narrow (lines : list (sec a)) :=
 forall pc0, pos_val (pc0+1) 0 lines <= pos_val pc0 0 lines + 24.
Definition Quota (t : asmProps.target a B C) (lines : list (sec a)) :=
 fit t /\ prices_ok t /\ narrow lines /\ no_install lines.
Theorem direct_cost : forall (c : machine_config a B C) (s1 : asm_state a) ms1 (io : ffi_state Ffi) (i : asm.asm a),
  fit c.(target) /\
  c.(prog_addresses) = s1.(asmSem.mem_domain) /\
  ffi_entry_pcs_disjoint c s1 (LENGTH (encode (asmProps.config c.(target)) i)) /\
  interference_ok c.(next_interfer) (proj c.(target) s1.(asmSem.mem_domain)) /\
  asm_step (asmProps.config c.(target)) s1 i
    (asm i (s1.(asmSem.pc) + n2w (LENGTH (encode (asmProps.config c.(target)) i)))%w s1) /\
  target_state_rel c.(target) s1 ms1 ->
  exists l ms2, l <= wordsOf c.(target) i /\ forall k,
    targetSem.evaluate c io (k + l) ms1 = targetSem.evaluate (shift_interfer l c) io k ms2 /\
    find_next_interference c io (k + l) ms1 =
      find_next_interference (shift_interfer l c) io k ms2 /\
    target_state_rel c.(target)
      (asm i (s1.(asmSem.pc) + n2w (LENGTH (encode (asmProps.config c.(target)) i)))%w s1) ms2 /\
    l <> 0.
Proof.
 intros c s1 ms1 io i H.
 destruct (cost_eval_step_find_next (wordsOf c.(target)) c s1 ms1 io i H) as (n&m&P).
 destruct (P 0) as (_&_&_&_&A).
 exists n,m. split; [exact A|]. intro k.
 destruct (P k) as (X&Y&Z&T&_). auto.
Qed.
Lemma four_words t i : 4 * wordsOf t i <= LENGTH (encode (asmProps.config t) i).
Proof. unfold wordsOf. pose proof (N.div_mod (LENGTH (encode (asmProps.config t) i)) 4 ltac:(lia));lia. Qed.

Local Open Scope word_scope.
Theorem skip_cost : forall n (s1 : asm_state a) (ms1 : B) (c : machine_config a B C)
    (io : ffi_state Ffi),
  fit c.(target) /\
  c.(prog_addresses) = s1.(asmSem.mem_domain) /\
  ffi_entry_pcs_disjoint c s1
    (n * LENGTH (encode (asmProps.config c.(target)) (Inst asm.Skip))) /\
  interference_ok c.(next_interfer) (proj c.(target) s1.(asmSem.mem_domain)) /\
  bytes_in_memory s1.(asmSem.pc)
    (FLAT (REPLICATE n (encode (asmProps.config c.(target)) (Inst asm.Skip)))) s1.(asmSem.mem)
    s1.(asmSem.mem_domain) /\
  (match asm.link_reg (asmProps.config c.(target)) with NONE => True | SOME r => s1.(asmSem.lr) = r end) /\
  (s1.(asmSem.be) = big_endian (asmProps.config c.(target))) /\
  s1.(asmSem.align) = code_alignment (asmProps.config c.(target)) /\ ~ s1.(asmSem.failed) /\
  target_state_rel c.(target) s1 ms1 ->
  exists l ms2, (4*l <= n * LENGTH (encode (asmProps.config c.(target)) (Inst asm.Skip)))%N /\ forall k,
    targetSem.evaluate c io (k + l) ms1 = targetSem.evaluate (shift_interfer l c) io k ms2 /\
    find_next_interference c io (k + l) ms1 =
      find_next_interference (shift_interfer l c) io k ms2 /\
    target_state_rel c.(target)
      (asmSem.upd_pc
        (s1.(asmSem.pc) +
         n2w (n * LENGTH (encode (asmProps.config c.(target)) (Inst asm.Skip)))) s1)
      ms2.
Proof.
  induction n as [|n IH] using N.peano_ind;
    intros s1 ms1 c io (Henc & Hdom & Hdis & Hint & Hb & Hlr & Hbe & Hal & Hf & Hrel).
  - exists 0%N, ms1. split; [lia|]. intros k. rewrite shift_interfer_0, N.add_0_r. unfold I.
    split; [reflexivity|split; [reflexivity|]].
    rewrite N.mul_0_l, (proj1 WORD_ADD_0), upd_pc_with_pc. exact Hrel.
  - set (cfg := asmProps.config c.(target)) in *.
    set (sk := encode cfg (Inst asm.Skip)) in *.
    rewrite (proj2 (REPLICATE_thm n sk)) in Hb. cbn [FLAT concat] in Hb.
    apply bytes_in_memory_APPEND in Hb as [Hb1 Hb2].
    destruct (direct_cost c s1 ms1 io (Inst asm.Skip)) as (l & ms2 & Bound & Hl).
    { split; [exact Henc|split; [exact Hdom|split; [|split; [exact Hint|split; [|exact Hrel]]]]].
      - apply (ffi_entry_pcs_disjoint_LENGTH_shorter c s1 (SUC n * LENGTH sk)).
        split; [exact Hdis|]. fold cfg sk. lia.
      - unfold asm_step. fold cfg sk. split; [exact Hb1|]. split; [exact Hlr|].
        split; [exact Hbe|]. split; [exact Hal|]. split; [reflexivity|].
        split; [exact Hf|]. apply asm_Skip_ok. }
    fold cfg sk in Hl.
    destruct (IH (asmSem.upd_pc (s1.(asmSem.pc) + n2w (LENGTH sk)) s1) ms2
                 (shift_interfer l c) io) as (l' & ms2' & Later & Hl').
    { rewrite shift_interfer_target. fold cfg sk.
      split; [exact Henc|]. split; [exact Hdom|].
      split.
      { unfold ffi_entry_pcs_disjoint in *. rewrite DISJOINT_ALT in *.
        intros x Hx (a0 & -> & Ha). apply (Hdis _ Hx).
        exists (LENGTH sk + a0)%N. cbn [asmSem.upd_pc asmSem.set_pc asmSem.pc].
        split; [|lia]. rewrite <- WORD_ADD_ASSOC, word_add_n2w. reflexivity. }
      split; [intros i ms; apply Hint|].
      split; [exact Hb2|]. split; [exact Hlr|]. split; [exact Hbe|].
      split; [exact Hal|]. split; [exact Hf|].
      destruct (Hl 0%N) as (_ & _ & H & _). exact H. }
    exists (l' + l)%N, ms2'. split.
    { rewrite shift_interfer_target in Later.
      pose proof (four_words c.(target) (Inst asm.Skip)) as W.
      unfold sk, cfg in *. nia. }
    intros k.
    destruct (Hl (k + l')%N) as (E1 & E2 & _ & _).
    destruct (Hl' k) as (E1' & E2' & E3').
    rewrite shift_interfer_target in E3'. fold cfg sk in E3'.
    rewrite shift_interfer_intro in E1', E2'.
    rewrite N.add_assoc, E1, E2, E1', E2'. split; [reflexivity|split; [reflexivity|]].
    revert E3'. unfold asmSem.upd_pc, asmSem.set_pc; cbn [asmSem.pc asmSem.regs asmSem.fp_regs
      asmSem.mem asmSem.mem_domain asmSem.lr asmSem.align asmSem.be asmSem.failed].
    match goal with |- target_state_rel _ ?x _ -> target_state_rel _ ?y _ =>
      replace y with x; [exact (fun H => H)|] end.
    f_equal. word_arith.
Qed.

Theorem padded_cost : forall (c : machine_config a B C) (s1 : asm_state a) ms1
    (io : ffi_state Ffi) i s2 bytes,
  fit c.(target) /\
  c.(prog_addresses) = s1.(asmSem.mem_domain) /\
  ffi_entry_pcs_disjoint c s1 (LENGTH bytes) /\
  interference_ok c.(next_interfer) (proj c.(target) s1.(asmSem.mem_domain)) /\
  bytes_in_memory s1.(asmSem.pc) bytes s2.(asmSem.mem) s1.(asmSem.mem_domain) /\
  asm_step_nop bytes (asmProps.config c.(target)) s1 i s2 /\
  s2 = asm i (s1.(asmSem.pc) + n2w (LENGTH bytes)) s1 /\
  target_state_rel c.(target) s1 ms1 /\
  (forall x, i <> asm.Call x) ->
  exists l ms2, (4*l <= LENGTH bytes)%N /\ forall k,
    targetSem.evaluate c io (k + l) ms1 = targetSem.evaluate (shift_interfer l c) io k ms2 /\
    find_next_interference c io (k + l) ms1 =
      find_next_interference (shift_interfer l c) io k ms2 /\
    target_state_rel c.(target) s2 ms2 /\ l <> 0%N.
Proof.
  intros c s1 ms1 io i s2 bytes (Henc & Hdom & Hdis & Hint & Hb2 & Hnop & Hs2 & Hrel & Hcall).
  destruct Hnop as (Hb & Hen & Hlr & Hbe & Hal & _ & Hf & Hok).
  subst s2.
  set (cfg := asmProps.config c.(target)) in *.
  apply enc_with_nop_thm in Hen as [n Hbytes].
  set (ei := encode cfg i) in *. set (sk := encode cfg (Inst asm.Skip)) in *.
  rewrite Hbytes in Hb. apply bytes_in_memory_APPEND in Hb as [Hb1 _].
  destruct (direct_cost c s1 ms1 io i) as (l & ms2 & Bound & Hl).
  { split; [exact Henc|]. split; [exact Hdom|]. split.
    { apply (ffi_entry_pcs_disjoint_LENGTH_shorter c s1 (LENGTH bytes)).
      split; [exact Hdis|]. rewrite Hbytes, LENGTH_app. fold cfg ei. lia. }
    split; [exact Hint|]. split; [|exact Hrel].
    unfold asm_step. fold cfg ei. split; [exact Hb1|]. split; [exact Hlr|].
    split; [exact Hbe|]. split; [exact Hal|]. split; [reflexivity|].
    split; [|exact Hok].
    rewrite (asm_failed_ignore_new_pc i (s1.(asmSem.pc) + n2w (LENGTH bytes))). exact Hf. }
  fold cfg ei in Hl.
  destruct (asm_pc_cases i s1 Hcall) as [Hind|Hupd].
  - exists l, ms2. split.
    { pose proof (four_words c.(target) i) as W. rewrite Hbytes, LENGTH_app. unfold ei, cfg in *. lia. }
    intros k. destruct (Hl k) as (E1 & E2 & E3 & E4).
    split; [exact E1|]. split; [exact E2|]. split; [|exact E4].
    rewrite (Hind _ (s1.(asmSem.pc) + n2w (LENGTH ei))). exact E3.
  - set (smid := asm i (s1.(asmSem.pc) + n2w (LENGTH ei)) s1) in *.
    destruct (asm_consts i (s1.(asmSem.pc) + n2w (LENGTH ei)) s1) as (Cbe & Clr & Cal & Cdom).
    fold smid in Cbe, Clr, Cal, Cdom.
    assert (Hpc : smid.(asmSem.pc) = s1.(asmSem.pc) + n2w (LENGTH ei)).
    { unfold smid. rewrite (Hupd (s1.(asmSem.pc) + n2w (LENGTH ei))). reflexivity. }
    destruct (skip_cost n smid ms2 (shift_interfer l c) io) as (l' & ms2' & Later & Hl').
    { rewrite shift_interfer_target. fold cfg sk.
      split; [exact Henc|]. split; [rewrite Cdom; exact Hdom|].
      split.
      { unfold ffi_entry_pcs_disjoint in *. rewrite DISJOINT_ALT in *.
        intros x Hx (a0 & -> & Ha). apply (Hdis _ Hx).
        exists (LENGTH ei + a0)%N. rewrite Hpc.
        split; [rewrite <- WORD_ADD_ASSOC, word_add_n2w; reflexivity|].
        rewrite Hbytes, LENGTH_app, LENGTH_FLAT_REPLICATE. fold ei sk. lia. }
      split; [rewrite Cdom; intros j ms; apply Hint|].
      split.
      { rewrite Hbytes in Hb2. apply bytes_in_memory_APPEND in Hb2 as [_ Hb2].
        rewrite Hpc, Cdom. fold ei sk in Hb2.
        rewrite (asm_mem_ignore_new_pc i (s1.(asmSem.pc) + n2w (LENGTH ei))) in Hb2.
        exact Hb2. }
      split; [rewrite Clr; exact Hlr|]. split; [rewrite Cbe; exact Hbe|].
      split; [rewrite Cal; exact Hal|].
      split; [unfold smid; rewrite (asm_failed_ignore_new_pc i (s1.(asmSem.pc) + n2w (LENGTH bytes))); exact Hf|].
      destruct (Hl 0%N) as (_ & _ & H & _). exact H. }
    exists (l' + l)%N, ms2'. split.
    { pose proof (four_words c.(target) i) as W. rewrite shift_interfer_target in Later.
      rewrite Hbytes, LENGTH_app, LENGTH_FLAT_REPLICATE. unfold ei, sk, cfg in *. lia. }
    intros k.
    destruct (Hl (k + l')%N) as (E1 & E2 & _ & E4).
    destruct (Hl' k) as (E1' & E2' & E3').
    rewrite shift_interfer_target in E3'. fold cfg sk in E3'.
    rewrite shift_interfer_intro in E1', E2'.
    rewrite N.add_assoc, E1, E2, E1', E2'. split; [reflexivity|split; [reflexivity|]].
    split; [|lia].
    revert E3'. rewrite Hpc. unfold smid.
    rewrite (Hupd (s1.(asmSem.pc) + n2w (LENGTH ei))), (Hupd (s1.(asmSem.pc) + n2w (LENGTH bytes))).
    unfold asmSem.upd_pc, asmSem.set_pc; cbn [asmSem.pc asmSem.regs asmSem.fp_regs
      asmSem.mem asmSem.mem_domain asmSem.lr asmSem.align asmSem.be asmSem.failed].
    match goal with |- target_state_rel _ ?x _ -> target_state_rel _ ?y _ =>
      replace y with x; [exact (fun H => H)|] end.
    f_equal. rewrite Hbytes, LENGTH_app, LENGTH_FLAT_REPLICATE. fold ei sk. word_arith.
Qed.

End Measures.
