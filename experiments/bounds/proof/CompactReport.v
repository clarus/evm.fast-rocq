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
From Candidate Require Import ExactMaximum Tight Splitting Calibrate PrefixGas Canonical CappedInputs Enumerate FunSize.
From Candidate Require Import Exhaustive CompleteInputs RecordProof SlimResult.
From Candidate Require TightPhase.
From Galette.cakeml.compiler.backend.semantics Require Import targetProps.
Definition after_boot i ms b :=
 fst (evaluate (machineConfig baselineSubmission) (sourceFfi i) b ms).
Theorem timed i o e C : qualifies C i o e ->
 exists a ms,23065<=a /\ a<=23077 /\ a<native baselineSubmission i /\
 forall b,after_boot i ms b=TimeOut <-> b<native baselineSubmission i-a.
Proof.
 intros Q. destruct (TightPhase.bootstrap_steps i (sourceFfi i)) as (a&ms&[L H]&D&_).
 assert (A:attempt i a=TimeOut).
 { unfold attempt. specialize (D 0). rewrite N.add_0_l in D. rewrite D;reflexivity. }
 apply (proj1 (timeout _ _ _ _ _ Q)) in A.
 exists a,ms. split;[exact L|]. split;[exact H|]. split;[exact A|].
 intro b. unfold after_boot. rewrite <- (D b).
 change (attempt i (b+a)=TimeOut <-> b<native baselineSubmission i-a).
 rewrite (timeout _ _ _ _ _ Q);lia.
Qed.
Theorem unconditional i : attempt i 23065=TimeOut.
Proof.
 destruct (TightPhase.bootstrap_steps i (sourceFfi i)) as (a&ms&[L H]&D&_).
 unfold attempt. specialize (D 0). rewrite N.add_0_l in D.
 destruct (evaluate (machineConfig baselineSubmission) (sourceFfi i) 23065 (initialState baselineSubmission i))
 as [r [post f]] eqn:E.
 cbn [fst]. destruct r;try reflexivity;
 pose proof (evaluate_clock_le _ _ _ _ _ _ _ _ E ltac:(discriminate) L) as J;
 rewrite D in J;discriminate.
Qed.
Theorem lower C i o e : qualifies C i o e -> 23066<=maximum C.
Proof. intro Q. pose proof (slow _ _ _ _ _ Q (unconditional i)). lia. Qed.
Theorem per_input i o e C s k : qualifies C i o e -> ready i s -> Minimal s entryName k o e ->
 23066 <= native baselineSubmission i /\ native baselineSubmission i<=5072256*k+5186101.
Proof.
 intros Q R M. pose proof (proj1 (timeout _ _ _ _ _ Q) (unconditional i)).
 split;[lia|]. pose proof (proj2 (timer _ _ _ _ Q)) as P.
 destruct Q as (G&E&O&_).
 destruct (SlimResult.pointwise _ _ _ G E O s k R M) as (n&L&Y).
 change (n<=price4 k) in L. rewrite SlimResult.linear in L.
 specialize (P n Y);lia.
Qed.
Corollary possible C :
 (exists i o e,qualifies C i o e) <-> 23066<=maximum C.
Proof.
 split.
 - intros (i&o&e&Q). exact (lower _ _ _ _ Q).
 - intro B. destruct (classical_dec (exists i o e,qualifies C i o e)) as [Y|Y];[exact Y|].
   assert (H:maximum C<=0).
   { apply feasibility. intros i o e Q. exfalso;apply Y. exists i,o,e;exact Q. }
   lia.
Qed.
Theorem gap C : maximum C=0 \/
 exists i o e, qualifies C i o e /\ shortest i o e (maximum C) /\
 23066<=maximum C /\
 exists a ms,23065<=a /\ a<=23077 /\ a<maximum C /\
 forall b,after_boot i ms b=TimeOut <-> b<maximum C-a.
Proof.
 destruct (classical_dec (exists i o e,qualifies C i o e)) as [Y|Y].
 - right. destruct (worst_in_class C Y) as (i&o&e&Q&S).
   exists i,o,e. split;[exact Q|]. split;[exact S|].
   split;[exact (lower _ _ _ _ Q)|].
   pose proof (timer _ _ _ _ Q) as P. unfold shortest in S,P.
   assert (D:maximum C=native baselineSubmission i).
   { apply N.le_antisymm;[exact (proj2 S _ (proj1 P))|exact (proj2 P _ (proj1 S))]. }
   rewrite D. exact (timed _ _ _ _ Q).
 - left. apply N.le_antisymm;[|lia]. apply feasibility.
   intros i o e Q. exfalso;apply Y;exists i,o,e;exact Q.
Qed.
