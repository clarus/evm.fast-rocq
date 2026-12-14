(** Price the joint histogram. Every count is per whole run. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.list.src Require Import list.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From Galette.cakeml.semantics.ffi Require Import ffi.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics SubmissionModel NatE Challenge Observations.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Uniform Tight Finite ExactMaximum EndToEnd SlimResult SlimScore.
From Candidate Require Import GlobalLoop Labels Roll Billed.
Open Scope N_scope.
Local Opaque menu.
Definition uniformLimit := 553769725967473593762699.
Theorem with_histogram t : Histogram t ->
 Certificate (priced baselineSubmission (price4 (1374869 + units menu t)))
  (finite (price4 (1374869 + units menu t))).
Proof. intro H. exact (SlimResult.complete _ (Billed.source t H)). Qed.
Theorem uniform_cutoff n : price4 (1374869+1688541*n)<referenceK <-> n<=uniformLimit.
Proof. rewrite SlimResult.crosses. unfold cutoff4,uniformLimit. lia. Qed.
Theorem word_counts : Histogram (fun _=>2^64) ->
 Certificate (priced baselineSubmission 157991054359568874376390474610101)
  (finite 157991054359568874376390474610101).
Proof. intro H. exact (SlimResult.complete _ (flat (2^64) H)). Qed.
Theorem grouped a b c : Histogram (groups a b c) ->
 EntryBudget (1374869+(1367253*a+233505*b+87783*c)).
Proof. intro H. apply Billed.source in H. rewrite three in H;exact H. Qed.
Theorem low_frame_counts :
 Histogram (groups (2^64) (2^64) (2^83)) ->
 exists n,n<referenceK /\ Certificate (priced baselineSubmission n) (finite n).
Proof.
 intro H. pose proof (grouped _ _ _ H) as A.
 eexists. split;[|exact (SlimResult.complete _ A)]. reflexivity.
Qed.
Theorem too_many s k i o e :
 ready i s -> Minimal s entryName k o e -> cutoff4 < k ->
 exists d, forall n, (d<=n)%nat ->
 LENGTH (names s k n)>683898946906566545829969 /\
 exists f c, In (f,c) menu /\ uniformLimit < occurrences (names s k n) f.
Proof.
 intros R M X. destruct (Roll.minimal_charge _ _ _ _ _ R M) as (d&L).
 exists d. intros n N. specialize (L n N). change FeeTable.initial with 1374869 in L.
 pose proof (sound_prices i s k n R) as W.
 unfold cutoff4 in X. split.
 - pose proof (weighted_length (names s k n));lia.
 - destruct (classical_dec (exists f c, In (f,c) menu /\ uniformLimit < occurrences (names s k n) f))
    as [Y|Y];[exact Y|].
   assert (A:units menu (occurrences (names s k n))<=units menu (fun _=>uniformLimit)).
   { apply increase. intros f c H. apply N.nlt_ge. intro B. apply Y;exists f,c;auto. }
   rewrite stretch,total_rate in A. pose proof (weighed (names s k n)). unfold uniformLimit in A. lia.
Qed.
