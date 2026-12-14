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
From Candidate Require Import FinalFormula Pointwise Envelope TightJoint.
From Candidate Require Roll FeeTable Tour Labels FinalFees RankCost.
From Candidate Require Import FinalScore SlimResult.
Definition early4 := 27912270983330101.
Definition value4 := price4 worstSource.
Definition model4 := price4 (baselineTicks+jointPeak).
Definition jointLimit := 935062886854843829480161543967.
Theorem certificate4 : Certificate (priced baselineSubmission value4) (finite value4).
Proof. exact (SlimResult.complete _ Uniform.source_bound). Qed.
Theorem structured : Certificate (priced baselineSubmission model4) (finite model4).
Proof. exact (SlimResult.complete _ (TightJoint.slack _ (Envelope.point joint))). Qed.
Theorem four_bounds : exactK<=value4 /\ value4<improvedK /\
 value4<=model4 /\ model4<=value4+27912270978144000.
Proof.
 split;[exact (proj1 (characterize _) certificate4)|].
 pose proof TightJoint.sandwich.
 unfold model4,value4,improvedK,baselineTicks. rewrite !linear,TariffMain.numeric. lia.
Qed.
Theorem improves b : price4 b < adjusted b.
Proof. rewrite linear,TariffMain.numeric;lia. Qed.
Theorem crosses4 : value4 < referenceK <-> EntryBudget cutoff4.
Proof. rewrite source_least. exact (SlimResult.crosses _). Qed.
Theorem close4 : model4 < referenceK <-> RollOption.StageBudget joint jointLimit.
Proof. rewrite Envelope.best. unfold model4. rewrite SlimResult.crosses.
 unfold baselineTicks,jointLimit,cutoff4;fold jointPeak;lia.
Qed.
Theorem joint_sufficient : RollOption.StageBudget joint jointLimit ->
 Certificate (priced baselineSubmission 4742878338226802743171638543339209653)
 (finite 4742878338226802743171638543339209653).
Proof. intros B. apply (SlimResult.complete cutoff4). apply source_least.
 rewrite Envelope.best in B. pose proof TightJoint.sandwich. unfold cutoff4,jointLimit in *; fold jointPeak in B;lia.
Qed.
Theorem staged i o e s k :
 declaredGasLimit i <= 200000000 ->
 sourceBehaviour i = Terminate o e -> coveredOutcome o ->
 ready i s -> Minimal s entryName k o e ->
 Within (finite (price4 (baselineTicks+RollOption.phaseA s k+RollOption.phaseB s k)))
     (matchingExecutionAt baselineSubmission i o e).
Proof.
 intros G E C R M.
 destruct (SlimResult.pointwise i o e G E C s k R M) as (n&L&Y).
 exists n;split;[|exact Y]. pose proof (SmartBudget.top_bound _ _ _ _ _ R M).
 cbn [Allows] in *. unfold baselineTicks in *. rewrite linear in L |- *. lia.
Qed.
Theorem early_numeric4 : feasible no_core early4.
Proof.
 intros i o e (G&E&C&s&k&R&M&H&V).
 pose proof (staged _ _ _ _ _ G E C R M) as T. rewrite H,V in T. exact T.
Qed.
Theorem early_maximum4 : maximum no_core <= early4.
Proof. exact (proj1 (feasibility _ _) early_numeric4). Qed.
Theorem grouped4 a b :
 Totals.budget StrideCorrect.grouped Totals.starts a ->
 Totals.budget StrideCorrect.grouped Totals.single b ->
 Certificate (priced baselineSubmission (price4 (1374869+(a+b))))
             (finite (price4 (1374869+(a+b)))).
Proof. intros A B. exact (SlimResult.complete _ (StrideTotals.to_source a b A B)). Qed.
Theorem turns4 n : Labels.CountBound n ->
 Certificate (priced baselineSubmission (price4 (1374869+1367253*n)))
   (finite (price4 (1374869+1367253*n))).
Proof. intro H. exact (SlimResult.complete _ (Labels.entries _ H)). Qed.
Example threshold4 n :
 price4 (1374869+1367253*n) < referenceK <-> n<=683898946906566545829969.
Proof. rewrite SlimResult.crosses. unfold cutoff4;lia. Qed.
Theorem adaptive4 i o e :
 declaredGasLimit i <= 200000000 ->
 sourceBehaviour i = Terminate o e -> coveredOutcome o ->
 exists s k, ready i s /\ Minimal s entryName k o e /\
 exists d, forall n, (d<=n)%nat ->
 Within (finite (price4 (adaptive s k n))) (matchingExecutionAt baselineSubmission i o e).
Proof.
 intros G E C. destruct (source_witness _ _ _ E) as (s&k&R&_&M).
 exists s,k. split;[exact R|]. split;[exact M|].
 destruct (SlimResult.pointwise _ _ _ G E C s k R M) as (steps&L&P).
 destruct (pick _ _ _ _ _ R M) as (d&A).
 exists d. intros n N. exists steps;split;[|exact P].
 specialize (A n N). cbn [Allows] in *. rewrite SlimResult.linear in L |- *. lia.
Qed.
