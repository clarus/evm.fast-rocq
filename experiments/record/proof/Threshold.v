From Galette Require Import Base.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics SubmissionModel NatE Challenge Observations.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Finite Tight SmartBudget RollOption EndToEnd SlimResult.
From Candidate.Round Require Import Mapped Observation Bridge Meter Attach Attempt MeasuredPhase Scale.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guest Events.
Open Scope N_scope.
Local Opaque baselineSubmission phaseA phaseB.
Implicit Types (D E:Policy).
Definition costs D b := Meter.cost D (routine guestFn_run_attempt) b.
Definition native b n := price4 (Bridge.paid + (9+b+n)).
Theorem scaled D E b w : costs D b -> Scale.less w D E ->
 forall i s k o e,ready i s->Minimal s entryName k o e->
 phaseB s k<=9+b+w*debt E s k.
Proof.
 intros P S i s k o e R M. pose proof (accounting D b P _ _ _ _ _ R M).
 pose proof (Scale.chain w D E s k S). lia.
Qed.
Theorem certificate D E b w n : costs D b -> Scale.less w D E ->
 StageBudget (debt E) n ->
 Certificate (priced baselineSubmission (native b (w*n))) (NatE.finite (native b (w*n))).
Proof.
 intros P S H. apply Bridge.from_validation. intros i G s R k o e C M.
 eapply N.le_trans;[exact (scaled _ _ _ _ P S i s k o e R M)|].
 apply N.add_le_mono_l,N.mul_le_mono_l. exact (H _ G _ R _ _ _ C M).
Qed.
Theorem challenge D E b w n : costs D b -> Scale.less w D E ->
 9+b+w*n<=Bridge.budget ->
 StageBudget (debt E) n ->
 Certificate (priced baselineSubmission Bridge.record) (NatE.finite Bridge.record).
Proof.
 intros P S U H. apply Bridge.attempt. intros i G s R k o e C M.
 eapply N.le_trans;[exact (scaled _ _ _ _ P S i s k o e R M)|].
 eapply N.le_trans;[|exact U]. apply N.add_le_mono_l,N.mul_le_mono_l. exact (H _ G _ R _ _ _ C M).
Qed.
Theorem pointwise D E b w : costs D b -> Scale.less w D E ->
 forall i o e s k, declaredGasLimit i <= 200000000 -> sourceBehaviour i=Terminate o e -> coveredOutcome o ->
 ready i s -> Minimal s entryName k o e ->
 Within (NatE.finite (native b (w*debt E s k))) (matchingExecutionAt baselineSubmission i o e).
Proof.
 intros P S i o e s k G T C R M.
 destruct (SlimResult.pointwise _ _ _ G T C _ _ R M) as (n&L&Y).
 exists n. split;[|exact Y]. cbn [Allows] in *.
 pose proof (Bridge.source_split _ _ _ _ _ G C R M).
 pose proof (scaled _ _ _ _ P S _ _ _ _ _ R M).
 unfold native. rewrite !SlimResult.linear in *. lia.
Qed.
