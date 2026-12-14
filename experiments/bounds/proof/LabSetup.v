(** Quantitative adaptation of Galette lab_to_targetProof/cc_setup.v at the pinned revision. See lab.py. *)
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
From Candidate Require Import Padding.
Section Goal.
Context {a : N} {B C Ffi : Type}.

(** The statement of [compile_correct] for one source state (Galette
    helper). *)
Definition priced_goal (p : word a) (s1 : labSem.state a config Ffi) : Prop :=
  forall res (mc_conf : machine_config a B C) s2 code2 labs (t1 : asm_state a) ms1,
    Quota mc_conf.(target) code2 ->
    oracle_tie mc_conf ms1 s1 /\
    labSem.evaluate s1 = (res, s2) /\ res <> Error /\
    encoder_correct mc_conf.(target) /\
    state_rel (mc_conf, (code2, (labs, p))) s1 t1 ms1 ->
    exists k (t2 : asm_state a) ms2, k <= 5 * clock s1 /\
      targetSem.evaluate mc_conf s1.(ffi) (s1.(clock) + k) ms1 = (res, (ms2, s2.(ffi))).

(** One machine step [l] followed by the induction hypothesis (Galette
    helper). *)
Lemma priced_step p (s1 s1' : labSem.state a config Ffi) (mc_conf : machine_config a B C) l ms1 ms2
    (t1' : asm_state a) code2 labs res s2 (Q : Quota mc_conf.(target) code2) :
  clock s1 <> 0 ->
  clock s1' = clock s1 - 1 ->
  ffi s1' = ffi s1 ->
  (forall k, targetSem.evaluate mc_conf (ffi s1) (k + l) ms1 =
             targetSem.evaluate (shift_interfer l mc_conf) (ffi s1) k ms2) ->
  l <> 0 -> l <= 6 ->
  priced_goal p s1' ->
  oracle_tie (shift_interfer l mc_conf) ms2 s1' ->
  labSem.evaluate s1' = (res, s2) -> res <> Error ->
  encoder_correct mc_conf.(target) ->
  state_rel (shift_interfer l mc_conf, (code2, (labs, p))) s1' t1' ms2 ->
  exists k (t2 : asm_state a) ms2', k <= 5 * clock s1 /\
    targetSem.evaluate mc_conf (ffi s1) (clock s1 + k) ms1 = (res, (ms2', ffi s2)).
Proof.
  intros Hc Hc' Hf Hev Hl Bound IH Ho Hs Hres Henc Hr.
  destruct (IH res (shift_interfer l mc_conf) s2 code2 labs t1' ms2 Q) as (k & t2 & ms2' & Price & E).
  { split; [exact Ho|]. split; [exact Hs|]. split; [exact Hres|]. split; [|exact Hr].
    rewrite shift_interfer_target. exact Henc. }
  exists (k + l - 1), t2, ms2'. split; [lia|]. rewrite Hc', Hf in E.
  replace (clock s1 + (k + l - 1)) with ((clock s1 - 1 + k) + l) by lia.
  rewrite Hev. exact E.
Qed.

End Goal.
