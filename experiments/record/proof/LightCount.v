From Galette Require Import Base.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics SubmissionModel NatE Challenge Observations.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Finite Tight SmartBudget RollOption EndToEnd SlimResult.
From Candidate.Round Require Import Mapped Observation Bridge Meter Attach Attempt MeasuredPhase Scale Threshold LightDispatch LightWeights.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guest Events.
Open Scope N_scope.
Local Opaque baselineSubmission phaseA phaseB.
Local Opaque units.
Lemma factor : Scale.less ceiling outer units.
Proof. unfold outer;exact smaller. Qed.
Local Opaque outer.
Definition events := debt units.
Definition limit := 453310500114881178493184.
Definition price := Eval vm_compute in (native ticks (ceiling*limit)).
Theorem below : price<10^295.
Proof. vm_compute;reflexivity. Qed.
Theorem claim : StageBudget events limit ->
 Certificate (priced baselineSubmission price) (NatE.finite price).
Proof.
 assert (Q:native ticks (ceiling*limit)=price) by (vm_cast_no_check (eq_refl price)).
 rewrite <- Q. exact (Threshold.certificate outer units ticks ceiling limit LightDispatch.run factor).
Qed.
Theorem pointwise i o e s k :
 declaredGasLimit i <= 200000000 -> sourceBehaviour i=Terminate o e -> coveredOutcome o ->
 ready i s -> Minimal s entryName k o e ->
 Within (NatE.finite (native ticks (ceiling*events s k))) (matchingExecutionAt baselineSubmission i o e).
Proof. exact (Threshold.pointwise outer units ticks ceiling LightDispatch.run factor i o e s k). Qed.
Theorem better : price<referenceK.
Proof. vm_compute;reflexivity. Qed.
Theorem sharp : referenceK<=native ticks (ceiling*(limit+1)).
Proof. vm_compute;discriminate. Qed.
Eval vm_compute in price.
