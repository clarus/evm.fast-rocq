From Galette Require Import Base.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics SubmissionModel NatE Challenge Observations.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Finite Tight SmartBudget RollOption EndToEnd SlimResult.
From Candidate.Round Require Import Mapped Observation.
Open Scope N_scope.
Local Opaque baselineSubmission phaseA phaseB.
Definition paid := 22318162261196869602080.
Definition early := 113203432438329389020373078581.
Definition record := 4742878338226802743171638543339209653.
Definition budget := 935062864536681568288794872137.
Theorem source_split i o e s k :
 declaredGasLimit i <= 200000000 -> coveredOutcome o ->
 ready i s -> Minimal s entryName k o e ->
 k <= paid + phaseB s k.
Proof.
 intros G C R M. pose proof (phaseA_done _ G _ R _ _ _ C M) as B.
 pose proof (SmartBudget.top_bound _ _ _ _ _ R M).
 unfold paid, measuredHash in *; lia.
Qed.
Theorem from_validation b : StageBudget phaseB b ->
 Certificate (priced baselineSubmission (price4 (paid+b))) (finite (price4 (paid+b))).
Proof.
 intros H. apply SlimResult.complete. intros i G s R k o e C M.
 specialize (H _ G _ R _ _ _ C M). pose proof (source_split i o e s k G C R M);lia.
Qed.
Theorem attempt : StageBudget phaseB budget ->
 Certificate (priced baselineSubmission record) (finite record).
Proof. intros H. exact (SlimResult.complete cutoff4 (source_if H)). Qed.
Theorem lower : record < referenceK.
Proof. reflexivity. Qed.
Theorem pointwise i o e s k :
 declaredGasLimit i <= 200000000 -> sourceBehaviour i=Terminate o e -> coveredOutcome o ->
 ready i s -> Minimal s entryName k o e ->
 Within (finite (early + 5072256*phaseB s k)) (matchingExecutionAt baselineSubmission i o e).
Proof.
 intros G E C R M.
 destruct (SlimResult.pointwise _ _ _ G E C _ _ R M) as (n&L&Y).
 exists n. split;[|exact Y]. cbn [Allows] in *.
 pose proof (source_split _ _ _ _ _ G C R M). rewrite SlimResult.linear in L.
 unfold early,paid in *;lia.
Qed.
Theorem before_validation i o e s k :
 declaredGasLimit i <= 200000000 -> sourceBehaviour i=Terminate o e -> coveredOutcome o ->
 ready i s -> Minimal s entryName k o e -> phaseB s k=0 ->
 Within (finite early) (matchingExecutionAt baselineSubmission i o e).
Proof.
 intros G E C R M Z. pose proof (pointwise _ _ _ _ _ G E C R M) as T.
 rewrite Z,N.mul_0_r,N.add_0_r in T. exact T.
Qed.
