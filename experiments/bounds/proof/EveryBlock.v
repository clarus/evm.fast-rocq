(** Pointwise minimum and attained upper envelope on each outcome class. *)
From Galette Require Import Base Classical.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From InitE.Guest Require Import Basic GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics SubmissionModel NatE Challenge Observations.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Uniform FinitePeak Finite.
Open Scope N_scope.
Local Opaque baselineSubmission.
From InitE.Baseline Require Import SubmissionFacts.
From Candidate Require Import Sharp Main Closure CertifiedPrice Compose EndToEnd.
From Candidate Require Import ExactMaximum Tight Splitting Calibrate PrefixGas Canonical CappedInputs Enumerate FunSize.
Local Opaque gridSize.
Definition class_invariant (C:Category) :=
 forall i j,guestHostMemory i=guestHostMemory j -> forall o e,C i o e -> C j o e.
Definition restrict (C:Category) : Category := fun i o e=>full i /\ C i o e.
Lemma same_class i j : guestHostMemory i=guestHostMemory j ->
 forall o e,acceptedOutput i o e <-> acceptedOutput j o e.
Proof.
 intros D o e. unfold acceptedOutput,outputByte,observedHost. rewrite D;reflexivity.
Qed.
Theorem limited_C C b : class_invariant C -> (feasible C b <-> feasible (restrict C) b).
Proof.
 intros V;split.
 - intros H i o e (G&E&O&_&U). apply H. exact (conj G (conj E (conj O U))).
 - intros H i o e (G&E&O&U). destruct (full_rep i) as (j&L&D&J).
   rewrite <- (host_result j i _ _ J).
   apply H. split;[lia|]. rewrite (host_behaviour _ _ J). split;[exact E|split;[exact O|]].
   split;[exact L|]. exact (V _ _ (eq_sym J) _ _ U).
Qed.
Theorem maximum_restricted C : class_invariant C -> maximum C=maximum (restrict C).
Proof.
 intro V. apply N.le_antisymm;apply feasibility.
 - apply (proj2 (limited_C C _ V)),feasibility;reflexivity.
 - apply (proj1 (limited_C C _ V)),feasibility;reflexivity.
Qed.
Theorem identical_scores :
 exactK = maximum (restrict all_inputs) /\
 acceptedK = maximum (restrict acceptedOutput) /\
 rejectedK = maximum (restrict rejected).
Proof.
 split;[apply maximum_restricted;intros i j H o e X;exact I|].
 split;apply maximum_restricted;intros i j H o e X.
 - exact (proj1 (same_class _ _ H _ _) X).
 - intro Y;apply X;exact (proj2 (same_class _ _ H _ _) Y).
Qed.
Theorem witnessed C : class_invariant C ->
 (exists i o e,qualifies C i o e) -> winner (restrict C) (maximum C).
Proof.
 intros V H. rewrite (maximum_restricted C V). apply worst_in_class.
 destruct H as (i&o&e&G&E&O&U). destruct (full_rep i) as (j&L&D&J).
 exists j,o,e. split;[lia|]. rewrite (host_behaviour _ _ J).
 split;[exact E|split;[exact O|]]. split;[exact L|]. exact (V _ _ (eq_sym J) _ _ U).
Qed.
Definition sufficient_tests (l:list InputBlob) b :=
 forall i, In i l -> forall o e,qualifies all_inputs i o e ->
 Within (finite b) (matchingExecutionAt baselineSubmission i o e).
Definition sufficient_source (l:list InputBlob) b :=
 forall i, In i l -> declaredGasLimit i <= 200000000 ->
 forall s, ready i s ->
 forall k out events, coveredOutcome out -> Minimal s entryName k out events -> k <= b.
Theorem finite_test_set :
 exists l, count l=gridSize /\ (forall i,In i l -> full i) /\
 (forall b, Certificate (priced baselineSubmission b) (finite b) <-> sufficient_tests l b) /\
 (forall b, EntryBudget b <-> sufficient_source l b).
Proof.
 destruct finite_cases as (l&N&H&G). exists l. split;[exact N|]. split;[exact H|]. split.
 - intros b. rewrite characterize, (proj1 identical_scores),<- feasibility.
   split.
   + intros T i L o e (D&S&C&U). apply T. exact (conj D (conj S (conj C (conj (H _ L) U)))).
   + intros T i o e (D&S&C&L&U). exact (T i (G _ L) o e (conj D (conj S (conj C U)))).
 - intros b. split;[intros T i _;apply T|].
   intros T i D s R k o e C M. destruct (full_rep i) as (j&L&Y&J).
   assert (Rj:ready j s) by (unfold ready;rewrite (host_state _ _ J);exact R).
   exact (T j (G _ L) ltac:(lia) s Rj k o e C M).
Qed.
