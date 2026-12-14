(** On the original theorem domain, timing is equivalent to excluding
    timeout at one fixed fuel. The existing infinity proof is only used
    to recover the result, never to infer a quantitative bound. *)
From Galette Require Import Base.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem targetProps.
From Galette.cakeml.semantics.ffi Require Import ffi.
From InitE.Guest Require Import GasLimit.
From InitE.InitE Require Import Challenge NatE SubmissionModel Observations SourceSemantics.
Open Scope N_scope.

Definition priced (s : Submission) (b : N) :=
 Build_Submission (code s) (finite b) (anchorPc s) (names s) (first s) (extra s).

Definition NoTimeout (s : Submission) (b : N) :=
 forall input, declaredGasLimit input <= 200000000 ->
 forall out events, sourceBehaviour input = Terminate out events ->
 coveredOutcome out ->
 fst (evaluate (machineConfig s) (sourceFfi input) b (initialState s input)) <> TimeOut.

Theorem lift_halt {S Q F} (mc : machine_config 64 S Q) (io : ffi_state F) ms
    n b out post fin :
 evaluate mc io n ms = (Halt out,(post,fin)) ->
 fst (evaluate mc io b ms) <> TimeOut ->
 evaluate mc io b ms = (Halt out,(post,fin)).
Proof.
 intros H Ht. destruct (N.le_ge_cases n b).
 - eapply evaluate_clock_le; [exact H|discriminate|assumption].
 - destruct (evaluate mc io b ms) as [r [post' fin']] eqn:E.
   cbn in Ht.
   pose proof (evaluate_clock_le mc io b n ms r post' fin' E Ht ltac:(lia)) as G.
   rewrite H in G. symmetry; exact G.
Qed.

Theorem finite_iff s b : Certificate s infinity ->
 (Certificate (priced s b) (finite b) <-> NoTimeout s b).
Proof.
 intros [_ Ha Hc]; split.
 - intros [_ _ H] i Hg o e Ho Hcov.
   destruct (H i Hg o e Ho Hcov) as [n [Hn [a [post [fin [He _]]]]]].
   change (n <= b) in Hn.
   change (evaluate (machineConfig s) (sourceFfi i) n (initialState s i) = (Halt a,(post,fin))) in He.
   rewrite (evaluate_clock_le _ _ _ _ _ _ _ _ He ltac:(discriminate) Hn).
   discriminate.
 - intro H. constructor.
   + reflexivity.
   + destruct Ha; constructor; assumption.
   + intros i Hg o e Ho Hcov.
     destruct (Hc i Hg o e Ho Hcov) as [n [_ [a [post [fin [He Hmatch]]]]]].
     exists b; split; [apply N.le_refl|].
     exists a,post,fin; split; [|exact Hmatch].
     exact (lift_halt _ _ _ _ _ _ _ _ He (H i Hg o e Ho Hcov)).
Qed.
