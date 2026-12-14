From Galette Require Import Base.
From InitE.InitE Require Import Challenge NatE SubmissionModel.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Cardinality Finite BoundFormula ExactMaximum.
Open Scope N_scope.
Local Opaque room baselineSubmission.
Theorem explicit_bound : Certificate (priced baselineSubmission room) (finite room).
Proof. exact (closed_form _ _ least_certificate). Qed.
Corollary ceiling : exactK<=room.
Proof. exact (proj1 (characterize _) explicit_bound). Qed.
