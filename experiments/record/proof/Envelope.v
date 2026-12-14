From Galette Require Import Base.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics SubmissionModel NatE Challenge Observations.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Finite Tight SmartBudget RollOption EndToEnd SlimResult.
From Candidate.Round Require Import Mapped Observation Bridge Meter Attach Attempt MeasuredPhase Scale Threshold LayerBound TinyCount TinyDispatch TinyWeights LoopCount LoopDispatch LoopWeights.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guest Events.
Open Scope N_scope.
Local Opaque baselineSubmission phaseA phaseB.
Definition coarse s k := Bridge.paid + (9+LoopDispatch.ticks + LoopWeights.ceiling*LoopCount.events s k).
Definition uniform s k := LayerBound.fixed + TinyWeights.ceiling*TinyCount.events s k.
Definition layered s k := LayerBound.fixed + LayerBound.bill s k.
Definition best s k := N.min (coarse s k) (N.min (uniform s k) (layered s k)).
Local Opaque LoopCount.events TinyCount.events LayerBound.bill.
Theorem source i o e s k :
 declaredGasLimit i <= 200000000 -> coveredOutcome o ->
 ready i s -> Minimal s entryName k o e -> k<=best s k.
Proof.
 intros G C R M. pose proof (Bridge.source_split _ _ _ _ _ G C R M) as H.
 unfold best;apply N.min_glb.
 - unfold coarse. eapply N.le_trans;[exact H|apply N.add_le_mono_l].
   exact (Threshold.scaled _ _ _ _ LoopDispatch.run LoopCount.factor _ _ _ _ _ R M).
 - apply N.min_glb.
   + unfold uniform. change (k<=Bridge.paid+(9+TinyDispatch.ticks)+TinyWeights.ceiling*TinyCount.events s k).
     rewrite <- N.add_assoc. eapply N.le_trans;[exact H|apply N.add_le_mono_l].
     exact (Threshold.scaled _ _ _ _ TinyDispatch.run TinyCount.factor _ _ _ _ _ R M).
   + exact (LayerBound.source _ _ _ _ _ G C R M).
Qed.
Theorem pointwise i o e s k :
 declaredGasLimit i <= 200000000 -> sourceBehaviour i=Terminate o e -> coveredOutcome o ->
 ready i s -> Minimal s entryName k o e ->
 Within (NatE.finite (5072256*best s k+5186101)) (matchingExecutionAt baselineSubmission i o e).
Proof.
 intros G T C R M. destruct (SlimResult.pointwise _ _ _ G T C _ _ R M) as (n&L&Y).
 exists n. split;[|exact Y]. cbn [Allows] in *. rewrite SlimResult.linear in L.
 pose proof (source _ _ _ _ _ G C R M). lia.
Qed.
Definition limit := 935062886854843829485664474217.
Definition below s k := coarse s k<=limit \/ uniform s k<=limit \/ layered s k<=limit.
Theorem claim :
 (forall i,declaredGasLimit i<=200000000->forall s,ready i s->forall k o e,
  coveredOutcome o->Minimal s entryName k o e->below s k) ->
 Certificate (priced baselineSubmission Bridge.record) (NatE.finite Bridge.record).
Proof.
 intro H. apply (SlimResult.complete limit).
 intros i G s R k o e C M. pose proof (source _ _ _ _ _ G C R M) as T.
 specialize (H i G s R k o e C M). unfold below in H;unfold best in T;lia.
Qed.
