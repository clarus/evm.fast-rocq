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
Definition candidateK := price worstSource.
Theorem finite_certificate :
 Certificate (priced baselineSubmission candidateK) (finite candidateK).
Proof. exact (Closure.complete _ source_bound). Qed.
Theorem some_finite_score :
 exists k, Certificate (priced baselineSubmission k) (finite k).
Proof. exists candidateK. exact finite_certificate. Qed.
Theorem uniform C : feasible C candidateK.
Proof.
 intros i o e (G&T&C'&_). exact (correct _ _ finite_certificate i G o e T C').
Qed.
Definition exactK := maximum all_inputs.
Definition acceptedK := maximum acceptedOutput.
Definition rejectedK := maximum rejected.
Theorem feasibility C b : feasible C b <-> maximum C <= b.
Proof. exact (optimal C b (ex_intro _ _ (uniform C))). Qed.
Theorem characterize b :
 Certificate (priced baselineSubmission b) (finite b) <-> exactK <= b.
Proof.
 rewrite <- (feasibility all_inputs b).
 split.
 - intros H i o e (G&T&C&_). exact (correct _ _ H i G o e T C).
 - intro H. constructor;[reflexivity|exact (Compose.transfer _ _ baselineSubmission_admitted)|].
   intros i G o e T C. exact (H i o e (conj G (conj T (conj C I)))).
Qed.
Theorem least_certificate :
 Certificate (priced baselineSubmission exactK) (finite exactK).
Proof. apply characterize;reflexivity. Qed.
Theorem bounded : exactK <= candidateK.
Proof. exact (proj1 (characterize _) finite_certificate). Qed.
Lemma major_classes b :
 exactK <= b <-> acceptedK <= b /\ rejectedK <= b.
Proof.
 unfold exactK,acceptedK,rejectedK. rewrite <- !feasibility.
 split.
 - intro H. split;intros i o e (G&T&C&_);apply H;exact (conj G (conj T (conj C I))).
 - intros (A&B) i o e (G&T&C&_).
   destruct (classical_dec (acceptedOutput i o e)) as [Y|Y].
   + exact (A i o e (conj G (conj T (conj C Y)))).
   + exact (B i o e (conj G (conj T (conj C Y)))).
Qed.
Theorem split_score : exactK = N.max acceptedK rejectedK.
Proof.
 apply N.le_antisymm.
 - apply major_classes;split;lia.
 - destruct (proj1 (major_classes exactK) (N.le_refl _));lia.
Qed.
Theorem worst_in_class C : (exists i o e, qualifies C i o e) -> winner C (maximum C).
Proof. apply realized. exists candidateK;apply uniform. Qed.
Theorem record_condition : exactK < referenceK <->
 exists n, n < referenceK /\ Certificate (priced baselineSubmission n) (finite n).
Proof.
 split.
 - intro H;exists exactK;exact (conj H least_certificate).
 - intros (n&L&P);apply characterize in P;lia.
Qed.
Theorem compiler_sufficient : worstSource <= cutoff -> exactK < referenceK.
Proof.
 intro H. exact (N.le_lt_trans _ _ _ bounded (proj2 (crosses _) H)).
Qed.
