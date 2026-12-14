(** Pointwise minimum and attained upper envelope on each outcome class. *)
From Galette Require Import Base Classical.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From InitE.Guest Require Import Basic GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics SubmissionModel NatE Challenge Observations.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Uniform FinitePeak Finite.
Open Scope N_scope.
From Candidate Require Import Sharp Main Closure CertifiedPrice Compose EndToEnd ExactMaximum Tight.
From Candidate Require RollOption StrideTotals Totals StrideCorrect.
From Candidate Require Import TariffResident TariffClosure TariffMain.
Definition baselineTicks := 5502930250.
Definition earlyK := 34890338729122741.
From Candidate Require Import SmartBudget.
From Candidate Require ClockCertificate.
Definition no_core := ClockCertificate.no_core.
Theorem two_stages i o e s k :
 declaredGasLimit i <= 200000000 ->
 sourceBehaviour i = Terminate o e -> coveredOutcome o ->
 ready i s -> Minimal s entryName k o e ->
 Within (finite (adjusted (baselineTicks+RollOption.phaseA s k+RollOption.phaseB s k)))
     (matchingExecutionAt baselineSubmission i o e).
Proof.
 intros G E C R M.
 destruct (TariffMain.pointwise i o e G E C s k R M) as (n&L&Y).
 exists n;split;[|exact Y]. pose proof (SmartBudget.top_bound _ _ _ _ _ R M).
 cbn [Allows] in *. unfold baselineTicks in *. rewrite TariffMain.numeric in L |- *. lia.
Qed.
Theorem early_numeric : feasible no_core earlyK.
Proof.
 intros i o e (G&E&C&s&k&R&M&H&V).
 pose proof (two_stages _ _ _ _ _ G E C R M) as T. rewrite H,V in T. exact T.
Qed.
Theorem early_maximum : maximum no_core <= earlyK.
Proof. exact (proj1 (feasibility _ _) early_numeric). Qed.
Definition late : Category := fun i o e => ~ no_core i o e.
Theorem reduce_record : exactK < referenceK <-> maximum late < referenceK.
Proof.
 split.
 - intro H. assert (L : maximum late <= exactK).
   { apply feasibility. intros i o e (G&E&C&_).
     exact (correct _ _ least_certificate i G o e E C). }
   lia.
 - intro H. assert (L : exactK <= N.max earlyK (maximum late)).
   { apply (proj1 (feasibility all_inputs _)). intros i o e (G&E&C&_).
     destruct (classical_dec (no_core i o e)) as [A|A].
     - apply (proj2 (feasibility no_core _) (N.le_trans _ _ _ early_maximum (N.le_max_l _ _))).
       exact (conj G (conj E (conj C A))).
     - apply (proj2 (feasibility late _) (N.le_max_r _ _)). exact (conj G (conj E (conj C A))). }
   assert (earlyK < referenceK) by reflexivity. lia.
Qed.
Theorem assembled a b :
 RollOption.StageBudget RollOption.phaseA a ->
 RollOption.StageBudget RollOption.phaseB b ->
 Certificate (priced baselineSubmission (adjusted (baselineTicks+a+b))) (finite (adjusted (baselineTicks+a+b))).
Proof. intros A B. exact (TariffClosure.complete _ (SmartBudget.pieces a b A B)). Qed.
Example remaining a b :
 adjusted (baselineTicks+a+b) < referenceK <-> a+b<=748050309483875063583028649123.
Proof. rewrite TariffMain.crosses. unfold targetBudget,baselineTicks. lia. Qed.

Definition improvedK := adjusted worstSource.
Theorem finite_adjusted :
 Certificate (priced baselineSubmission improvedK) (finite improvedK).
Proof. exact (TariffClosure.complete _ Uniform.source_bound). Qed.
Theorem bounds : exactK<=improvedK /\ improvedK < candidateK.
Proof.
 split.
 - exact (proj1 (characterize _) finite_adjusted).
 - unfold improvedK, candidateK,price. rewrite TariffMain.numeric,Faster.numeric. lia.
Qed.
Theorem better_iff : improvedK < referenceK <-> worstSource <= targetBudget.
Proof. exact (TariffMain.crosses _). Qed.
Theorem win : EntryBudget targetBudget ->
 exists n, n < referenceK /\ Certificate (priced baselineSubmission n) (finite n).
Proof.
 intros A. exists improvedK. split;[apply better_iff,source_least,A|apply finite_adjusted].
Qed.
