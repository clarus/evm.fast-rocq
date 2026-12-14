From Galette Require Import Base.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From Galette.cakeml.compiler.encoders.asm Require Import asmProps.
From Galette.cakeml.semantics.ffi Require Import ffi.
From InitE.Guest Require Import GasLimit.
From InitE.InitE Require Import Challenge NatE SubmissionModel Observations SourceSemantics.
From InitE.Target Require Import Configuration.
From InitE.Baseline Require Import Submission SubmissionFacts BootstrapCopyChecked BootstrapComposition.
From Candidate Require Import Finite Boot.
Open Scope N_scope.

Definition NativeBudget (b : N) :=
 forall input, declaredGasLimit input <= 200000000 ->
 forall out events, sourceBehaviour input = Terminate out events -> coveredOutcome out ->
 forall ms, target_state_rel riscvTarget bootstrapEndpoint ms ->
 exists n, n <= b /\ exists result post fin,
 evaluate (machineConfig baselineSubmission) (sourceFfi input) n ms =
   (Halt result,(post,fin)) /\ matchingResult input out events result (io_events fin).

Lemma transfer s k : Admitted s -> Admitted (priced s k).
Proof. intros H. destruct H; constructor;assumption. Qed.
Local Opaque baselineSubmission.
Theorem from_native b : NativeBudget b ->
 Certificate (priced baselineSubmission (23077+b)) (finite (23077+b)).
Proof.
 intro H; constructor.
 - reflexivity.
 - exact (transfer _ _ baselineSubmission_admitted).
 - intros i Hg o e Ho Hcov.
   destruct (bootstrap_steps i (sourceFfi i)) as (c&ms&Hc&Hs&Hr&_).
   destruct (H i Hg o e Ho Hcov ms Hr) as (n&Hn&r&post&fin&He&Hm).
   exists (n+c); split; [cbn [Allows]; lia|].
   exists r,post,fin. split; [|exact Hm].
   exact (eq_trans (Hs n) He).
Qed.
Print Assumptions from_native.
