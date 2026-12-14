From Galette Require Import Base.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics SubmissionModel NatE Challenge Observations.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Finite Tight SmartBudget RollOption EndToEnd SlimResult.
From Candidate.Round Require Import Mapped Observation Bridge Meter Attach Attempt MeasuredPhase Scale Allowances LocalFinish SevenScan.
From Candidate Require Import Reduced.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guest Events.
Open Scope N_scope.
Local Opaque baselineSubmission phaseA phaseB.
Definition debit := Eval vm_compute in (match MeasuredPhase.scan fees Reduced.entry with
 |Some b=>b|None=>0 end).
Theorem counted : MeasuredPhase.scan fees Reduced.entry=Some debit.
Proof. vm_cast_no_check (eq_refl (Some debit)). Qed.
Definition price := Eval vm_compute in price4 (Bridge.paid+debit).
Lemma legal : price<10^295.
Proof. vm_compute;reflexivity. Qed.
Theorem claim :
 enough Allowances.truncate (2^192) ->
 enough Allowances.pop (2^192) ->
 enough Allowances.encode (2^192) ->
 enough Allowances.witness (2^192) ->
 enough Allowances.frames (2^192) ->
 enough Allowances.euclidean (2^192) ->
 enough Allowances.division (2^192) ->
 Certificate (Finite.priced baselineSubmission price) (NatE.finite price).
Proof.
 intros A B C D E F G.
 assert (H:sufficient sites) by (apply Allowances.covered;assumption).
 assert (K:price4 (Bridge.paid+debit)=price) by (vm_cast_no_check (eq_refl price)).
 rewrite <-K. apply Bridge.from_validation. exact (validation_cost _ _ (SevenScan.all H) counted).
Qed.
Eval vm_compute in debit.
Eval vm_compute in price.
