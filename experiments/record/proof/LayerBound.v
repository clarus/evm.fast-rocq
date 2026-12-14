From Galette Require Import Base.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics SubmissionModel NatE Challenge Observations.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Finite Tight SmartBudget RollOption EndToEnd SlimResult.
From Candidate.Round Require Import Mapped Observation Bridge Meter Attach Attempt MeasuredPhase Scale Threshold Four Classes TinyDispatch Bands.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guest Events.
Open Scope N_scope.
Local Opaque baselineSubmission phaseA phaseB.
Definition frames := debt (route_for frameWeight).
Definition transactions := debt (route_for txWeight).
Definition largeTurns := debt (route_for large).
Definition smallTurns := debt (route_for small).
Local Opaque outer route_for.
Definition bill s k := Four.mix (frames s k) (transactions s k) (largeTurns s k) (smallTurns s k).
Definition fixed := Eval vm_compute in (Bridge.paid + (9+ticks)).
Lemma amount : fixed = 22318162261198815035995.
Proof. reflexivity. Qed.
Theorem validation i s k o e : ready i s->Minimal s entryName k o e->
 phaseB s k<=9+ticks+bill s k.
Proof.
 intros R M. eapply N.le_trans;[exact (accounting outer ticks TinyDispatch.run _ _ _ _ _ R M)|].
 apply N.add_le_mono_l. exact (Four.chain _ _ _ _ _ s k stratified).
Qed.
Theorem source i o e s k : declaredGasLimit i <= 200000000 -> coveredOutcome o ->
 ready i s -> Minimal s entryName k o e -> k<=fixed+bill s k.
Proof.
 intros G C R M. pose proof (Bridge.source_split _ _ _ _ _ G C R M).
 pose proof (validation _ _ _ _ _ R M). change (k<=Bridge.paid+(9+ticks)+bill s k). lia.
Qed.
Theorem pointwise i o e s k :
 declaredGasLimit i <= 200000000 -> sourceBehaviour i=Terminate o e -> coveredOutcome o ->
 ready i s -> Minimal s entryName k o e ->
 Within (NatE.finite (5072256*(fixed+bill s k)+5186101)) (matchingExecutionAt baselineSubmission i o e).
Proof.
 intros G T C R M. destruct (SlimResult.pointwise _ _ _ G T C _ _ R M) as (n&L&Y).
 exists n. split;[|exact Y]. cbn [Allows] in *. rewrite SlimResult.linear in L.
 pose proof (source _ _ _ _ _ G C R M). lia.
Qed.
Definition estimate a b c d:=5072256*(fixed+Four.mix a b c d)+5186101.
Theorem sufficient a b c d : StageBudget frames a->StageBudget transactions b->
 StageBudget largeTurns c->StageBudget smallTurns d->
 Certificate (priced baselineSubmission (estimate a b c d)) (NatE.finite (estimate a b c d)).
Proof.
 intros A B C D. unfold estimate. rewrite <- SlimResult.linear. apply SlimResult.complete.
 intros i G s P k o e H M.
 eapply N.le_trans;[exact (source _ _ _ _ _ G H P M)|apply N.add_le_mono_l].
 specialize (A _ G _ P _ _ _ H M). specialize (B _ G _ P _ _ _ H M).
 specialize (C _ G _ P _ _ _ H M). specialize (D _ G _ P _ _ _ H M).
 unfold bill,Four.mix. lia.
Qed.
Definition price := Eval vm_compute in estimate (2^77) (2^77) (2^83) (2^89).
Theorem better : price<referenceK.
Proof. vm_compute;reflexivity. Qed.
Theorem claim :
 StageBudget frames (2^77)->StageBudget transactions (2^77)->
 StageBudget largeTurns (2^83)->StageBudget smallTurns (2^89)->
 Certificate (priced baselineSubmission price) (NatE.finite price).
Proof.
 assert (K:estimate (2^77) (2^77) (2^83) (2^89)=price) by (vm_cast_no_check (eq_refl price)).
 rewrite <-K. apply sufficient.
Qed.
Eval vm_compute in fixed.
Eval vm_compute in price.
