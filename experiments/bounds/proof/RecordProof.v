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
From Candidate Require Import EveryBlock NumericWitness Exhaustive WitnessMax SlimScore CompleteInputs.
From Candidate Require Import SlimResult.
(** A lower bound needs only a covered source witness and a single timeout.
    It does not need a reconstruction of the target post-state. *)
Theorem slow C i o e b :
 qualifies C i o e -> attempt i b=TimeOut -> b<maximum C.
Proof.
 intros Q H. apply N.nle_gt. intro A.
 exact (proj1 (restricted_time _ _) A _ _ _ Q H).
Qed.
Theorem exact_steps C i o e b :
 qualifies C i o e -> attempt i b=TimeOut -> attempt i (N.succ b)<>TimeOut ->
 shortest i o e (N.succ b) /\ N.succ b<=maximum C.
Proof.
 intros Q T S. split.
 - assert (E:native baselineSubmission i=N.succ b).
   { apply (proj1 (timeout _ _ _ _ _ Q)) in T.
     assert (~N.succ b<native baselineSubmission i)
       by (intro Y;apply S;exact (proj2 (timeout _ _ _ _ _ Q) Y)).
     lia. }
   rewrite <- E. exact (timer _ _ _ _ Q).
 - pose proof (slow _ _ _ _ _ Q T);lia.
Qed.
Theorem interval C b : class_invariant C ->
 (b<maximum C <->
  exists i o e,full i /\ qualifies C i o e /\ attempt i b=TimeOut).
Proof.
 intro A. split.
 - intro B. destruct (classical_dec (exists i o e,full i /\ qualifies C i o e /\ attempt i b=TimeOut))
     as [Y|Y];[assumption|].
   exfalso. apply (N.lt_irrefl b). eapply N.lt_le_trans;[exact B|].
   rewrite (maximum_restricted C A). apply restricted_time.
   intros i o e (G&E&O&L&U) D. apply Y. exists i,o,e. split;[exact L|].
   exact (conj (conj G (conj E (conj O U))) D).
 - intros (i&o&e&_&Q&H). exact (slow _ _ _ _ _ Q H).
Qed.
Definition observedA := 8812180923291.
Definition observedR := 8812180923345.
Theorem calibrate i o e j a f :
 qualifies acceptedOutput i o e -> attempt i (observedA-1)=TimeOut ->
 qualifies rejected j a f -> attempt j (observedR-1)=TimeOut ->
 observedA <= acceptedK /\ observedR <= rejectedK /\ observedR<=exactK.
Proof.
 intros X T Y S. pose proof (slow _ _ _ _ _ X T) as A. pose proof (slow _ _ _ _ _ Y S) as B.
 change (observedA-1<acceptedK) in A. change (observedR-1<rejectedK) in B.
 rewrite split_score. lia.
Qed.
Definition leanPrice b := 23077+6*((7313+3)*(2*((4+1)*((61+2)*(b+1)+3))+1)+2*7313)+7.
Theorem lean_parameters b : leanPrice b=27654480*b+29126096.
Proof. unfold leanPrice;lia. Qed.
Example reference_check : leanPrice 171504882327449394932453567860=referenceK.
Proof. reflexivity. Qed.
Theorem relative b : 10000*price4 b<=1835*leanPrice b.
Proof. rewrite SlimResult.linear,lean_parameters;lia. Qed.
