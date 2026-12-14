From Galette Require Import Base.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics SubmissionModel NatE Challenge Observations.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Finite Tight SmartBudget RollOption EndToEnd SlimResult.
From Candidate.Round Require Import Mapped Observation Bridge Meter Attach Attempt MeasuredPhase Scale Threshold Envelope LayerBound TinyDispatch LightDispatch LoopDispatch.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guest Events.
Open Scope N_scope.
Local Opaque baselineSubmission phaseA phaseB.
Definition model b D s k := Bridge.paid + (9+b+debt D s k).
Definition sparse := model LoopDispatch.ticks LoopDispatch.outer.
Definition light := model LightDispatch.ticks LightDispatch.outer.
Definition full := model TinyDispatch.ticks TinyDispatch.outer.
Definition best s k := N.min (sparse s k) (N.min (light s k) (full s k)).
Local Opaque LoopDispatch.outer LightDispatch.outer TinyDispatch.outer.
Lemma charge b D i o e s k :
 costs D b -> declaredGasLimit i<=200000000 -> coveredOutcome o ->
 ready i s -> Minimal s entryName k o e -> k<=model b D s k.
Proof.
 intros A G C R M. unfold model.
 eapply N.le_trans;[exact (Bridge.source_split _ _ _ _ _ G C R M)|apply N.add_le_mono_l].
 exact (accounting D b A _ _ _ _ _ R M).
Qed.
Theorem source i o e s k :
 declaredGasLimit i <= 200000000 -> coveredOutcome o ->
 ready i s -> Minimal s entryName k o e -> k<=best s k.
Proof.
 intros G C R M. unfold best;apply N.min_glb.
 - exact (charge _ _ _ _ _ _ _ LoopDispatch.run G C R M).
 - apply N.min_glb;[exact (charge _ _ _ _ _ _ _ LightDispatch.run G C R M)|
                    exact (charge _ _ _ _ _ _ _ TinyDispatch.run G C R M)].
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
Definition excess s k := Envelope.limit<sparse s k /\ Envelope.limit<light s k /\
 Envelope.limit<full s k /\ ~Envelope.below s k.
Definition obstruction := exists i s k o e,declaredGasLimit i<=200000000 /\ ready i s /\
 coveredOutcome o /\ Minimal s entryName k o e /\ excess s k.
Theorem claim : ~obstruction ->
 Certificate (priced baselineSubmission Bridge.record) (NatE.finite Bridge.record).
Proof.
 intro H. apply (SlimResult.complete Envelope.limit).
 intros i G s R k o e C M. pose proof (source _ _ _ _ _ G C R M) as T.
 pose proof (Envelope.source _ _ _ _ _ G C R M) as V.
 destruct (N.le_gt_cases k Envelope.limit);[assumption|].
 exfalso;apply H. exists i,s,k,o,e;split;[exact G|split;[exact R|split;[exact C|split;[exact M|]]]].
 unfold excess,Envelope.below. unfold best in T;unfold Envelope.best in V;lia.
Qed.
Theorem better : Bridge.record<referenceK.
Proof. exact Bridge.lower. Qed.
