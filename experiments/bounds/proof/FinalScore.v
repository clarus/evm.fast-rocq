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
Definition modelK := adjusted (baselineTicks + jointPeak).
Theorem model_bound : Certificate (priced baselineSubmission modelK) (finite modelK).
Proof.
 exact (TariffClosure.complete _ (TightJoint.slack _ (Envelope.point joint))).
Qed.
Theorem affordable : modelK < referenceK <-> jointPeak <= TightJoint.limit.
Proof.
 unfold modelK. rewrite TariffMain.crosses. unfold targetBudget,baselineTicks,TightJoint.limit;lia.
Qed.
Theorem quality : exactK<=improvedK /\ improvedK<=modelK /\
 modelK<=improvedK+34890338722680000.
Proof.
 split;[apply (proj1 FinalFormula.bounds)|].
 pose proof TightJoint.sandwich.
 unfold modelK,improvedK,baselineTicks. rewrite !TariffMain.numeric. lia.
Qed.
Theorem sufficient :
 RollOption.StageBudget joint TightJoint.limit ->
 Certificate (priced baselineSubmission (adjusted targetBudget)) (finite (adjusted targetBudget)) /\
 adjusted targetBudget < referenceK.
Proof.
 intros A. split;[apply TariffClosure.complete,TightJoint.joint_limit,A|apply TariffMain.crosses;reflexivity].
Qed.
Theorem by_turns n : Labels.CountBound n ->
 Certificate (priced baselineSubmission (adjusted (1374869+1367253*n)))
   (finite (adjusted (1374869+1367253*n))).
Proof. intro H. exact (TariffClosure.complete _ (Labels.entries _ H)). Qed.
Definition turnLimit := (targetBudget-1374869)/1367253.
Example turn_threshold n :
 adjusted (1374869+1367253*n) < referenceK <-> n<=turnLimit.
Proof. rewrite TariffMain.crosses. unfold turnLimit,targetBudget;lia. Qed.
Eval vm_compute in turnLimit.
Theorem grouped a b :
 Totals.budget StrideCorrect.grouped Totals.starts a ->
 Totals.budget StrideCorrect.grouped Totals.single b ->
 Certificate (priced baselineSubmission (adjusted (1374869+(a+b))))
             (finite (adjusted (1374869+(a+b)))).
Proof. intros A B. exact (TariffClosure.complete _ (StrideTotals.to_source a b A B)). Qed.
Definition adaptive s k n :=
 N.min (baselineTicks + joint s k)
   (1374869 + N.min (Tour.total FeeTable.rates (Roll.turns s k n))
     (RankCost.total FeeTable.rates (FinalFees.turns StrideCorrect.grouped s k n))).
Theorem pick i s k o e : ready i s -> Minimal s entryName k o e ->
 exists d, forall n, (d<=n)%nat -> k<=adaptive s k n.
Proof.
 intros R M.
 destruct (Roll.minimal_charge _ _ _ _ _ R M) as (x&H).
 destruct (StrideTotals.charged _ _ _ _ _ R M) as (y&L).
 pose proof (SmartBudget.top_bound _ _ _ _ _ R M) as A.
 exists (x+y)%nat. intros n N. specialize (H n ltac:(lia)). specialize (L n ltac:(lia)).
 change FeeTable.initial with 1374869 in H. unfold adaptive,baselineTicks,joint. lia.
Qed.
Theorem adaptive_price i o e :
 declaredGasLimit i <= 200000000 ->
 sourceBehaviour i = Terminate o e -> coveredOutcome o ->
 exists s k, ready i s /\ Minimal s entryName k o e /\
 exists d, forall n, (d<=n)%nat ->
 Within (finite (adjusted (adaptive s k n))) (matchingExecutionAt baselineSubmission i o e).
Proof.
 intros G E C. destruct (source_witness _ _ _ E) as (s&k&R&_&M).
 exists s,k. split;[exact R|]. split;[exact M|].
 destruct (TariffMain.pointwise _ _ _ G E C s k R M) as (steps&L&P).
 destruct (pick _ _ _ _ _ R M) as (d&A).
 exists d. intros n N. exists steps;split;[|exact P].
 specialize (A n N). cbn [Allows] in *. rewrite TariffMain.numeric in L |- *. lia.
Qed.
