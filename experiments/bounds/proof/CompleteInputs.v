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
From Candidate Require Import EveryBlock NumericWitness Exhaustive WitnessMax SlimScore.
From Galette.cakeml.compiler.backend.semantics Require Import targetProps.
Definition attempt i b :=
 fst (evaluate (machineConfig baselineSubmission) (sourceFfi i) b (initialState baselineSubmission i)).
Lemma timer i o e C : qualifies C i o e -> shortest i o e (native baselineSubmission i).
Proof.
 intros Q. destruct (uniform C i o e Q) as (n&_&H).
 exact (Exhaustive.price _ _ _ _ _ H).
Qed.
Theorem timeout i o e C b : qualifies C i o e ->
 (attempt i b=TimeOut <-> b<native baselineSubmission i).
Proof.
 intro Q. destruct (timer _ _ _ _ Q) as [(a&post&fin&H&M) L].
 unfold attempt. split.
 - intro T. apply N.nle_gt. intro B.
   rewrite (evaluate_clock_le _ _ _ _ _ _ _ _ H ltac:(discriminate) B) in T. discriminate.
 - intro B.
   destruct (classical_dec (attempt i b=TimeOut)) as [Y|Y];[exact Y|].
   pose proof (lift_halt _ _ _ _ _ _ _ _ H Y) as R.
   assert (native baselineSubmission i<=b).
   { apply L. exists a,post,fin. exact (conj R M). }
   lia.
Qed.
Theorem restricted_time C b : maximum C<=b <->
 forall i o e,qualifies C i o e -> attempt i b<>TimeOut.
Proof.
 rewrite <- feasibility. split.
 - intros H i o e Q T. apply (proj1 (timeout _ _ _ _ _ Q)) in T.
   destruct (H _ _ _ Q) as (n&L&P).
   pose proof (proj2 (timer _ _ _ _ Q) _ P).
   change (n<=b) in L;lia.
 - intros H i o e Q. exists (native baselineSubmission i). split.
   + exact (proj1 (N.nlt_ge _ _) (fun L=>H _ _ _ Q (proj2 (timeout _ _ _ _ _ Q) L))).
   + exact (proj1 (timer _ _ _ _ Q)).
Qed.
Definition target := 4742878338226802743171638543342138895.
Lemma previous C : maximum C < referenceK <-> maximum C<=target.
Proof. unfold target,referenceK;lia. Qed.
Theorem record_condition :
 (exists n, n<referenceK /\ Certificate (priced baselineSubmission n) (finite n)) <->
 forall i o e, qualifies (remaining all_inputs) i o e -> attempt i target <> TimeOut.
Proof.
 rewrite <- ExactMaximum.record_condition. unfold exactK.
 rewrite (critical all_inputs ltac:(intros i j H o e X;exact I)),previous,restricted_time. reflexivity.
Qed.
Theorem candidate :
 (forall i o e, qualifies (remaining all_inputs) i o e -> attempt i target <> TimeOut) ->
 Certificate (priced baselineSubmission target) (finite target).
Proof.
 intro H. apply characterize. destruct (proj2 record_condition H) as (n&L&B).
 apply characterize in B. unfold referenceK in L. unfold target. lia.
Qed.
Definition combined := N.min value4 nativePeak.
Theorem combined_bound :
 Certificate (priced baselineSubmission combined) (finite combined).
Proof.
 apply characterize. apply N.min_glb.
 - exact (proj1 four_bounds).
 - exact (proj1 WitnessMax.bounds).
Qed.
