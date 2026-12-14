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
From Galette.HOL.src.list.src Require Import list.
From Candidate Require Import EveryBlock GlobalLoop Labels Billed Quantity SlimResult SlimScore.
From Candidate Require Import Profile TracePeak.
From Candidate Require RollOption SmartBudget.
Definition phaseLimit := 103895876317204869942851608246.
Definition stageLimit := 467531443427421914740080771983.
Definition conspicuous s k :=
 jointLimit < RollOption.phaseA s k + RollOption.phaseB s k /\
 (stageLimit < RollOption.phaseA s k \/ stageLimit < RollOption.phaseB s k) /\
 (exists t,phaseLimit < spent t s k) /\
 exists d, forall n, (d<=n)%nat ->
 LENGTH (Labels.names s k n)>683898946906566545829969 /\
 exists f c, In (f,c) menu /\ uniformLimit < occurrences (Labels.names s k n) f.
Definition exceptional : Category := fun i o e=>
 exists s k,ready i s /\ Minimal s entryName k o e /\ conspicuous s k.
Lemma necessary i s k o e : ready i s -> Minimal s entryName k o e ->
 cutoff4 < k -> conspicuous s k.
Proof.
 intros R M X. pose proof (SmartBudget.top_bound _ _ _ _ _ R M).
 pose proof (too_many _ _ _ _ _ R M X) as T.
 unfold cutoff4 in X. split;[unfold jointLimit;lia|].
 split;[unfold stageLimit;lia|]. split;[|exact T].
 destruct (classical_dec (exists t,phaseLimit<spent t s k)) as [Y|Y];[exact Y|].
 assert (B:forall t,spent t s k<=phaseLimit).
 { intro t. apply N.nlt_ge. intro D. apply Y;exists t;exact D. }
 pose proof (all_phases _ _ _ _ M). unfold whole,combined in *.
 unfold phaseLimit in B. pose proof (B Startup). pose proof (B Decode).
 pose proof (B HashTree). pose proof (B CheckBlock). pose proof (B FinalizeBlock).
 pose proof (B SystemTx). pose proof (B ReadTx). pose proof (B ApplyTx). pose proof (B Report). lia.
Qed.
Definition fastK := 4742878338226802743171638543339209653.
Definition remaining (C:Category) : Category :=
 fun i o e=>full i /\ C i o e /\ exceptional i o e.
Definition normal : Category := fun i o e=>~exceptional i o e.
Theorem outside : feasible normal fastK.
Proof.
 intros i o e (G&E&C&F).
 destruct (source_witness _ _ _ E) as (s&k&R&_&M).
 destruct (SlimResult.pointwise _ _ _ G E C s k R M) as (n&L&P).
 assert (B:k<=cutoff4).
 { apply N.nlt_ge. intro X. apply F;exists s,k. split;[exact R|].
   split;[exact M|exact (necessary _ _ _ _ _ R M X)]. }
 exists n;split;[|exact P]. change (n<=price4 cutoff4).
 change (n<=price4 k) in L. rewrite !linear in L |- *. lia.
Qed.
Theorem narrow C : class_invariant C ->
 maximum (remaining C)<=maximum C /\
 maximum C<=N.max fastK (maximum (remaining C)).
Proof.
 intro A. split.
 - apply feasibility. intros i o e (G&E&O&_&U&_).
   exact (proj2 (feasibility C _) (N.le_refl _) i o e (conj G (conj E (conj O U)))).
 - rewrite (maximum_restricted C A) at 1. apply feasibility.
   intros i o e (G&E&O&L&U).
   destruct (classical_dec (exceptional i o e)) as [H|H].
   + apply (proj2 (feasibility (remaining C) _) (N.le_max_r _ _)).
     exact (conj G (conj E (conj O (conj L (conj U H))))).
   + apply (proj2 (feasibility normal _) (N.le_trans _ _ _
       (proj1 (feasibility _ _) outside) (N.le_max_l _ _))).
     exact (conj G (conj E (conj O H))).
Qed.
Theorem critical C : class_invariant C ->
 (maximum C < referenceK <-> maximum (remaining C)<referenceK).
Proof.
 intro A. destruct (narrow C A). assert (fastK<referenceK) by reflexivity. lia.
Qed.
Theorem both : (exists n, n < referenceK /\ Certificate (priced baselineSubmission n) (finite n))
 <->
 maximum (remaining acceptedOutput)<referenceK /\ maximum (remaining rejected)<referenceK.
Proof.
 rewrite <- record_condition,split_score,N.max_lub_lt_iff.
 unfold acceptedK,rejectedK. assert (A:class_invariant acceptedOutput).
 { intros i j H o e X. exact (proj1 (same_class _ _ H _ _) X). }
 assert (B:class_invariant rejected).
 { intros i j H o e X Y;apply X;exact (proj2 (same_class _ _ H _ _) Y). }
 rewrite (critical _ A),(critical _ B);reflexivity.
Qed.
