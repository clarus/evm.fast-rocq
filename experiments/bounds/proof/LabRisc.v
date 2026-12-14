From Galette Require Import Base Classical.
From Stdlib Require Import Setoid.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.num.extra_theories Require Import bit.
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
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require Import
  basic bytes inst compile_lemmas rl_syntax rl_invariants rl_nop rl_labels rl_compute rl_remove
  code_props pos_props shmem cc_setup cc_asm cc_jump cc_ffi cc_install cc_share.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
  mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.
From InitE.Target Require Import ReducedTypes Configuration ReducedEncoderCases.
From InitE.InitE Require Import SubmissionModel.
From Candidate Require Import Padding LabProof Width.
Open Scope N_scope.

Theorem lab_to_riscv {F} sub (s1 : labSem.state 64 config F) s2 code2 labs t1 ms1 p result :
 narrow code2 -> no_install code2 ->
 oracle_tie (machineConfig sub) ms1 s1 ->
 labSem.evaluate s1 = (Halt result, s2) ->
 state_rel (machineConfig sub, (code2,(labs,p))) s1 t1 ms1 ->
 exists ms2, targetSem.evaluate (machineConfig sub) s1.(ffi) (6*clock s1) ms1 =
  (Halt result,(ms2,s2.(ffi))).
Proof.
 intros P S O E R.
 assert (Q : Quota riscvTarget code2).
 { split; [exact fit_riscv|]. split; [exact control_prices|]. split; assumption. }
 destruct (lab_cost s1 (Halt result) (machineConfig sub) s2 code2 labs t1 ms1 p Q)
    as (k&u&v&H&T).
 - split; [exact O|]. split; [exact E|]. split; [discriminate|].
   split; [exact reduced_riscv_encoder_correct|exact R].
 - exists v. exact (evaluate_clock_le _ _ _ (6*clock s1) _ _ _ _ T ltac:(discriminate) ltac:(lia)).
Qed.
Print Assumptions lab_to_riscv.
