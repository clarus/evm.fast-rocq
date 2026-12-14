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
Definition baselineTicks := 940783947759321352322.
Definition earlyK := 11456688166862941157532641521.
Definition no_core : Category := fun i o e =>
 exists s k, ready i s /\ Minimal s entryName k o e /\
   RollOption.phaseA s k = 0 /\ RollOption.phaseB s k = 0.
Theorem two_stages i o e s k :
 declaredGasLimit i <= 200000000 ->
 sourceBehaviour i = Terminate o e -> coveredOutcome o ->
 ready i s -> Minimal s entryName k o e ->
 Within (finite (price (baselineTicks+RollOption.phaseA s k+RollOption.phaseB s k)))
     (matchingExecutionAt baselineSubmission i o e).
Proof.
 intros G E C R M.
 destruct (pointwise i o e G E C s k R M) as (n&L&Y).
 exists n;split;[|exact Y]. pose proof (RollOption.top_bound _ _ _ _ _ R M).
 cbn [Allows] in *. unfold price,baselineTicks in *. rewrite Faster.numeric in L |- *. lia.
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
 Certificate (priced baselineSubmission (price (baselineTicks+a+b))) (finite (price (baselineTicks+a+b))).
Proof. intros A B. exact (complete _ (RollOption.pieces a b A B)). Qed.
Example remaining a b :
 price (baselineTicks+a+b) < referenceK <-> a+b<=389468905063399295629402773225.
Proof. rewrite crosses. unfold cutoff,baselineTicks. lia. Qed.
Theorem grouped a b :
 Totals.budget StrideCorrect.grouped Totals.starts a ->
 Totals.budget StrideCorrect.grouped Totals.single b ->
 Certificate (priced baselineSubmission (price (1374869+(a+b)))) (finite (price (1374869+(a+b)))).
Proof. intros A B. exact (complete _ (StrideTotals.to_source a b A B)). Qed.
