From Galette Require Import Base.
From InitE.InitE Require Import Challenge NatE SubmissionModel.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Volume Finite BoundsROM ExactMaximum.
Open Scope N_scope.
Local Opaque volume baselineSubmission.
Theorem explicit_bound : Certificate (priced baselineSubmission volume) (finite volume).
Proof. exact (closed_form _ _ least_certificate). Qed.
Corollary ceiling : exactK<=volume.
Proof. exact (proj1 (characterize _) explicit_bound). Qed.
