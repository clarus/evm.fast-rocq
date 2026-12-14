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

From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics Observations Challenge NatE.
From InitE.Baseline Require Import Submission BootstrapCopyChecked.
From Candidate Require Import Finite Compose Tight LabRisc.
Local Opaque baselineSubmission bootstrapEndpoint.

From Galette.cakeml.compiler.backend Require stackLang.
From Galette.cakeml.compiler.backend.semantics Require stackSem.
From Candidate Require Import ExactStackPrice EndToEnd.
From Candidate Require FlattenSupport ExactFlatStart.

From Galette.cakeml.compiler.backend Require backend word_to_word.
From InitE.Compilation Require CompilerConfig FrontendWords.
From Candidate Require Import ExactFront StackLink.
From Candidate Require WReal WLink.

From Candidate Require Import RawBarPrice.
From Candidate Require Faster WordChecked MeasureStack WTarget Labels Roll.
Definition Setup := Faster.assembled WordChecked.optimized 92 7313.
Definition price b := Faster.score 7313 b.
Theorem candidate b : Setup -> EntryBudget b ->
 Certificate (priced baselineSubmission (price b)) (finite (price b)).
Proof.
 exact (Faster.finite_if_ready WordChecked.optimized 92 7313 b
  WordChecked.word_pipeline_eq WTarget.checked_table).
Qed.
Definition K := 2088553871056036516102382383233453301.
Example reference_price : price referenceSource = K.
Proof. reflexivity. Qed.
Theorem conditional_reference : Setup -> EntryBudget referenceSource ->
 Certificate (priced baselineSubmission K) (finite K).
Proof. apply (candidate referenceSource). Qed.
Lemma improvement : 1000*K < 441*referenceK.
Proof. reflexivity. Qed.
Theorem weighted b : Setup -> Roll.LoopBudget b ->
 Certificate (priced baselineSubmission (price (1374869+b))) (finite (price (1374869+b))).
Proof. intros S L. apply candidate; [exact S|exact (Roll.loop_budget _ L)]. Qed.
Theorem coarse : Setup -> Labels.CountBound (2^77) ->
 Certificate (priced baselineSubmission 2516099114759930515414836354208698493)
             (finite 2516099114759930515414836354208698493).
Proof. intros S L. exact (candidate _ S (Labels.entries _ L)). Qed.
Definition cutoff := 389468906004183243388724125547.
Definition unweightedCutoff := 284855038536527799455347.
Theorem crosses b : price b < referenceK <-> b <= cutoff.
Proof. unfold price. rewrite Faster.numeric. unfold referenceK,cutoff. lia. Qed.
Theorem count_crosses n : price (1374869+1367253*n) < referenceK <-> n <= unweightedCutoff.
Proof. rewrite crosses. unfold cutoff,unweightedCutoff. lia. Qed.
