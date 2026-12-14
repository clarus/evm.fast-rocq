From Galette Require Import Base.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics SubmissionModel NatE Challenge Observations.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Finite Tight SmartBudget RollOption EndToEnd SlimResult.
From Candidate.Round Require Import Mapped Observation Bridge Meter Attach Attempt MeasuredPhase Scale Threshold Envelope LayerBound TinyCount TinyWeights TinyDispatch LoopCount LoopWeights LoopDispatch Weighted Four Bands.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guest Events.
Open Scope N_scope.
Local Opaque baselineSubmission phaseA phaseB.
Local Opaque LoopDispatch.outer TinyDispatch.outer.
Lemma first s k : Weighted.sparse s k <= Envelope.coarse s k.
Proof.
 unfold Weighted.sparse,Weighted.model,Envelope.coarse.
 apply N.add_le_mono_l,N.add_le_mono_l. exact (Scale.chain _ _ _ _ _ LoopCount.factor).
Qed.
Lemma second s k : Weighted.full s k <= Envelope.uniform s k.
Proof.
 unfold Weighted.full,Weighted.model,Envelope.uniform.
 rewrite N.add_assoc. apply N.add_le_mono_l. exact (Scale.chain _ _ _ _ _ TinyCount.factor).
Qed.
Lemma third s k : Weighted.full s k <= Envelope.layered s k.
Proof.
 unfold Weighted.full,Weighted.model,Envelope.layered.
 rewrite N.add_assoc. apply N.add_le_mono_l. exact (Four.chain _ _ _ _ _ _ _ stratified).
Qed.
Theorem best s k : Weighted.best s k<=Envelope.best s k.
Proof.
 pose proof (first s k);pose proof (second s k);pose proof (third s k).
 unfold Weighted.best,Envelope.best;lia.
Qed.
Theorem exact_test s k : Weighted.excess s k <-> Envelope.limit < Weighted.best s k.
Proof.
 pose proof (best s k).
 unfold Weighted.excess,Envelope.below,Weighted.best.
 unfold Weighted.best,Envelope.best in H;lia.
Qed.
Theorem claim : StageBudget Weighted.best Envelope.limit ->
 Certificate (priced baselineSubmission Bridge.record) (NatE.finite Bridge.record).
Proof.
 intros M;apply Weighted.claim. intros (i&s&k&o&e&G&R&C&V&X).
 apply exact_test in X. specialize (M _ G _ R _ _ _ C V);lia.
Qed.
Theorem best_possible : Bridge.record<referenceK /\
 referenceK<=price4 (Envelope.limit+1).
Proof. split;[exact Bridge.lower|rewrite SlimResult.linear;vm_compute;discriminate]. Qed.
