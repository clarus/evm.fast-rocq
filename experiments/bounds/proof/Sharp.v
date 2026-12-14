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
Lemma host_input sub i j : guestHostMemory i=guestHostMemory j ->
 initialState sub i=initialState sub j.
Proof.
 intros D. assert (E: initialMemory sub i = initialMemory sub j) by
  (apply functional_extensionality;intro;unfold initialMemory;rewrite D;reflexivity).
 unfold initialState; rewrite E;reflexivity.
Qed.
Lemma host_result i j o e : guestHostMemory i=guestHostMemory j ->
 matchingExecutionAt baselineSubmission i o e=matchingExecutionAt baselineSubmission j o e.
Proof.
 intro D. unfold matchingExecutionAt,matchingResult,acceptedOutput,outputByte,observedHost,sourceFfi.
 rewrite (host_input baselineSubmission i j D), D. reflexivity.
Qed.
Definition Category := InputBlob -> outcome -> list io_event -> Prop.
Definition all_inputs : Category := fun _ _ _ => True.
Definition rejected : Category := fun i o e => ~acceptedOutput i o e.
Definition qualifies (C:Category) i o e :=
 declaredGasLimit i <= 200000000 /\ sourceBehaviour i = Terminate o e /\
 coveredOutcome o /\ C i o e.
Definition shortest i o e n := first (matchingExecutionAt baselineSubmission i o e) n.
Definition times (C:Category) h n := exists i o e,
 guestHostMemory i=h /\ qualifies C i o e /\ shortest i o e n.
Lemma deterministic C : single (times C).
Proof.
 intros h n m (i&o&e&A&(_&T&_)&X) (j&r&v&B&(_&U&_)&Y).
 assert (D:guestHostMemory i=guestHostMemory j) by congruence.
 rewrite (host_behaviour i j D),U in T. injection T as -> ->.
 unfold shortest in X,Y. rewrite (host_result i j _ _ D) in X.
 exact (N.le_antisymm _ _ (proj2 X _ (proj1 Y)) (proj2 Y _ (proj1 X))).
Qed.
Definition maximum C := peak (times C).
Definition feasible (C:Category) b := forall i o e, qualifies C i o e ->
 Within (finite b) (matchingExecutionAt baselineSubmission i o e).
Definition winner C b := exists i o e, qualifies C i o e /\ shortest i o e b.
Lemma exists_time C i o e :
 (exists b, feasible C b) -> qualifies C i o e -> exists n, shortest i o e n.
Proof. intros (b&F) Q. destruct (F _ _ _ Q) as (n&_&E). apply first_exists;exists n;exact E. Qed.
Lemma optimal C b : (exists w, feasible C w) -> (feasible C b <-> maximum C <= b).
Proof.
 intro Ex. split.
 - intro F. apply peak_least;[apply deterministic|].
   intros h k (i&o&e&_&Q&(_&M)). destruct (F _ _ _ Q) as (n&L&E).
   exact (N.le_trans _ _ _ (M _ E) L).
 - intros H i o e Q. destruct (exists_time _ _ _ _ Ex Q) as (k&K).
   assert (L:k<=maximum C).
   { apply (proj1 (peak_spec _ (deterministic C)) (guestHostMemory i)). exists i,o,e;auto. }
   exists k; split;[cbn [Allows];lia|exact (proj1 K)].
Qed.
Lemma realized C : (exists b, feasible C b) -> (exists i o e, qualifies C i o e) ->
 winner C (maximum C).
Proof.
 intros Ex (i&o&e&Q). destruct (peak_spec _ (deterministic C)) as [_ [(h&x&y&z&_&P&M)|F]].
 - exists x,y,z;auto.
 - destruct (exists_time _ _ _ _ Ex Q) as (n&N).
   exfalso;apply (F (guestHostMemory i) n). exists i,o,e;auto.
Qed.
