(** A closed-form, deliberately large, execution bound for any submission
    satisfying the issued challenge. It also applies to an infinity claim. *)
From Galette Require Import Base.
From InitE.InitE Require Import Challenge NatE SubmissionModel.
From Candidate Require Import TightSpace Finite TotalMachine.
Local Opaque extent.
Theorem closed_form s k : Certificate s k ->
 Certificate (priced s extent) (finite extent).
Proof.
 intros [_ Ha Hc]. constructor.
 - reflexivity.
 - destruct Ha; constructor;assumption.
 - intros i G o e T C.
   destruct (Hc i G o e T C) as (n&_&a&p&f&H&W).
   destruct (short_run _ _ _ _ _ _ H) as (j&L&Y).
   exists j. split;[exact L|]. exists a,p,f;split;[exact Y|exact W].
Qed.
From InitE.Baseline Require Import Submission.
From Candidate Require Import ExactMaximum.
Theorem explicit_bound : Certificate (priced baselineSubmission extent) (finite extent).
Proof. exact (closed_form _ _ least_certificate). Qed.
Corollary ceiling : (exactK<=extent)%N.
Proof. exact (proj1 (characterize _) explicit_bound). Qed.
