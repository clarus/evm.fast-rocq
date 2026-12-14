From Galette Require Import Base.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics SubmissionModel NatE Challenge Observations.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Finite Tight SmartBudget RollOption EndToEnd SlimResult.
From Candidate.Round Require Import Mapped Observation Bridge Meter Attach Attempt MeasuredPhase Scale Allowances Potential WideClaim Envelope LayerBound Weighted Dominance.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guest Events.
Open Scope N_scope.
Local Opaque baselineSubmission phaseA phaseB.
Theorem from_counts n : StageBudget Weighted.best n ->
 Certificate (Finite.priced baselineSubmission (5072256*n+5186101)) (NatE.finite (5072256*n+5186101)).
Proof.
 intros M. rewrite <- SlimResult.linear. apply SlimResult.complete.
 intros i G s P k o e C H.
 exact (N.le_trans _ _ _ (Weighted.source i o e s k G C P H) (M _ G _ P _ _ _ C H)).
Qed.
Theorem from_windows :
 Potential.target Allowances.truncate (2^448) ->
 Potential.target Allowances.pop (2^640) ->
 Potential.target Allowances.encode (2^640) ->
 Potential.target Allowances.witness (2^448) ->
 Potential.target Allowances.frames (2^352) ->
 Potential.target Allowances.euclidean (2^128) ->
 Potential.target Allowances.division (2^272) ->
 Certificate (Finite.priced baselineSubmission WideClaim.price) (NatE.finite WideClaim.price).
Proof. intros. apply WideClaim.claim;apply Potential.enough;assumption. Qed.
Definition small := Eval vm_compute in LayerBound.estimate (2^40) (2^32) (2^48) (2^64).
Theorem margin : 10000000*small<referenceK.
Proof. vm_compute;reflexivity. Qed.
Theorem from_layers :
 StageBudget LayerBound.frames (2^40) -> StageBudget LayerBound.transactions (2^32) ->
 StageBudget LayerBound.largeTurns (2^48) -> StageBudget LayerBound.smallTurns (2^64) ->
 Certificate (Finite.priced baselineSubmission small) (NatE.finite small).
Proof.
 assert (K:LayerBound.estimate (2^40) (2^32) (2^48) (2^64)=small) by (vm_cast_no_check (eq_refl small)).
 rewrite <-K;apply LayerBound.sufficient.
Qed.
Eval vm_compute in small.
Definition per_gas f (c:N) := forall i,declaredGasLimit i<=200000000 ->
 forall s,ready i s->forall k o e,coveredOutcome o->Minimal s entryName k o e->
 f s k<=(1+declaredGasLimit i)*c.
Lemma amortized f c n : 200000001*c<=n ->per_gas f c->StageBudget f n.
Proof.
 intros A M i G s R k o e C H. eapply N.le_trans;[exact (M _ G _ R _ _ _ C H)|].
 eapply N.le_trans;[|exact A]. apply N.mul_le_mono_r;lia.
Qed.
Theorem from_gas :
 per_gas LayerBound.frames (2^49)->per_gas LayerBound.transactions (2^49)->
 per_gas LayerBound.largeTurns (2^55)->per_gas LayerBound.smallTurns (2^61)->
 Certificate (Finite.priced baselineSubmission LayerBound.price) (NatE.finite LayerBound.price).
Proof.
 intros A B C D. refine (LayerBound.claim
 (amortized _ _ _ _ A)
 (amortized _ _ _ _ B)
 (amortized _ _ _ _ C)
 (amortized _ _ _ _ D));vm_compute;discriminate.
Qed.
