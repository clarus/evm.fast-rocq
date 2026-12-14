From Galette Require Import Base.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics SubmissionModel NatE Challenge Observations.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Finite Tight SmartBudget RollOption EndToEnd SlimResult.
From Candidate.Round Require Import Mapped Observation Bridge Meter Attach Attempt MeasuredPhase VersionDispatch.
Open Scope N_scope.
Local Opaque baselineSubmission phaseA phaseB.
Definition remainder := debt outer.
Definition reserved := 183795928344456933621714371441.
Definition basePrice := 932260000320741748304342450833026997.
Definition budget := 751266958510386895863950102776.
Theorem reduction i s k o e : ready i s -> Minimal s entryName k o e ->
 phaseB s k<=183795906026294672424844769361+remainder s k.
Proof. exact (accounting _ _ VersionDispatch.run i s k o e). Qed.
Theorem source_split i o e s k :
 declaredGasLimit i <= 200000000 -> coveredOutcome o ->
 ready i s -> Minimal s entryName k o e ->
 k<=reserved+remainder s k.
Proof.
 intros G C R M. pose proof (Bridge.source_split _ _ _ _ _ G C R M).
 pose proof (reduction _ _ _ _ _ R M).
 unfold Bridge.paid,reserved in *;lia.
Qed.
Theorem transfer b : StageBudget remainder b ->
 Certificate (priced baselineSubmission (price4 (reserved+b))) (NatE.finite (price4 (reserved+b))).
Proof.
 intros H. apply SlimResult.complete. intros i G s R k o e C M.
 specialize (H _ G _ R _ _ _ C M). pose proof (source_split i o e s k G C R M);lia.
Qed.
Theorem attempt : StageBudget remainder budget ->
 Certificate (priced baselineSubmission Bridge.record) (NatE.finite Bridge.record).
Proof.
 intros H. apply Bridge.attempt. intros i G s R k o e C M.
 specialize (H _ G _ R _ _ _ C M).
 pose proof (reduction i s k o e R M). unfold Bridge.budget,budget in *;lia.
Qed.
Theorem pointwise i o e s k :
 declaredGasLimit i <= 200000000 -> sourceBehaviour i=Terminate o e -> coveredOutcome o ->
 ready i s -> Minimal s entryName k o e ->
 Within (NatE.finite (basePrice+5072256*remainder s k)) (matchingExecutionAt baselineSubmission i o e).
Proof.
 intros G E C R M.
 destruct (Bridge.pointwise _ _ _ _ _ G E C R M) as (n&L&Y).
 exists n. split;[|exact Y]. cbn [Allows] in *.
 pose proof (reduction i s k o e R M).
 unfold Bridge.early,basePrice in *;lia.
Qed.
Theorem early i o e s k :
 declaredGasLimit i <= 200000000 -> sourceBehaviour i=Terminate o e -> coveredOutcome o ->
 ready i s -> Minimal s entryName k o e -> remainder s k=0 ->
 Within (NatE.finite basePrice) (matchingExecutionAt baselineSubmission i o e).
Proof.
 intros G E C R M Z. pose proof (pointwise _ _ _ _ _ G E C R M) as T.
 rewrite Z,N.mul_0_r,N.add_0_r in T. exact T.
Qed.
