From Galette Require Import Base Classical.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem targetProps.
From Galette.cakeml.semantics.ffi Require Import ffi.
From InitE.InitE Require Import MachineInitialization SubmissionModel SourceSemantics.
From InitE.Guest Require Import HostMemory.
From InitE.Target Require Import ReducedTypes Configuration.
From Candidate Require Import FiniteShape StepLink History FunSize Volume Numbered FinitePeak.
Open Scope N_scope.
Local Opaque volume.
Lemma fit sub z x n : distance sub z x n -> n<=volume.
Proof.
 intros H. destruct (universe z) as (l&L&U). rewrite <- L.
 apply (length_price (distance sub z) (unique_distance sub z) (previous sub z) l x n);[|exact H].
 intros [s h] k [A _]. exact (U s h A).
Qed.
Theorem short_run sub i k o s f :
 evaluate (machineConfig sub) (sourceFfi i) k (initialState sub i)=(Halt o,(s,f)) ->
 exists n,n<=volume /\
 evaluate (machineConfig sub) (sourceFfi i) n (initialState sub i)=(Halt o,(s,f)).
Proof.
 intro H.
 set (m:=initialState sub i). set (io:=sourceFfi i). fold m io in H.
 assert (K:finished sub m io k) by (unfold finished;rewrite H;discriminate).
 destruct (first_exists _ (ex_intro _ k K)) as (n&N&B).
 exists n. split.
 - apply (fit sub m (m,ffi_state_ffi_state io)).
   split;[split;[left;reflexivity|reflexivity]|].
   exists io;split;[reflexivity|]. split;[reflexivity|]. exact (conj N B).
 - unfold finished in N. specialize (B k K).
   destruct (evaluate (machineConfig sub) io n m) as [r [t g]] eqn:E.
   rewrite (evaluate_clock_le _ _ n k _ _ _ _ E N B) in H. exact H.
Qed.
