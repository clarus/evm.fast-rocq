From Galette Require Import Base Classical.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.list.src Require Import list.
From Galette.cakeml.compiler.encoders.asm Require Import asmProps.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem targetProps.
From Galette.cakeml.semantics.ffi Require Import ffi.
From InitE.InitE Require Import MachineInitialization SubmissionModel SourceSemantics.
From InitE.Guest Require Import HostMemory.
From InitE.Target Require Import ReducedTypes Configuration.
From Candidate Require Import Synthesis FiniteShape.
Open Scope N_scope.
From Candidate Require Import StepLink.
From Candidate Require Import OneClock.
Section Time.
Context (sub : Submission) (z:riscv_state).
Let mc := machineConfig sub.
Implicit Types (s t:riscv_state) (io out:ffi_state HostMemory).
Lemma invariant n s io out : live z s -> recorded io -> recorded out ->
 ffi_state_ffi_state io=ffi_state_ffi_state out ->
 fst (evaluate mc io n s) = fst (evaluate mc out n s).
Proof.
 revert s io out. induction n using N.peano_ind;intros s io out L A B H;[reflexivity|].
 rewrite !one_tick by apply challenge_stable.
 pose proof (no_history sub s io out A B H) as K. fold mc in K.
 destruct (evaluate mc io 1 s) as [r [t f]] eqn:U.
 destruct (evaluate mc out 1 s) as [r' [t' g]] eqn:V.
 unfold screen in K;cbn [fst snd] in K. injection K as R T D. subst r' t'.
 destruct r;try reflexivity.
 destruct (ongoing sub _ _ _ _ _ L A U) as [N M].
 destruct (ongoing sub _ _ _ _ _ L B V) as [_ O].
 exact (IHn t f g N M O D).
Qed.
Definition finished s io n := fst (evaluate mc io n s) <> TimeOut.
Definition distance (x:riscv_state*HostMemory) n :=
 live z (fst x) /\ exists io, recorded io /\ ffi_state_ffi_state io=snd x /\
 finished (fst x) io n /\ forall k, finished (fst x) io k -> n<=k.
Lemma unique_distance x n m : distance x n -> distance x m -> n=m.
Proof.
 intros (L&i&A&I&U&P) (_&j&B&J&V&Q).
 assert (K:forall k,finished (fst x) i k <-> finished (fst x) j k).
 { intro k. unfold finished. rewrite (invariant k _ i j L A B ltac:(congruence));reflexivity. }
 apply N.le_antisymm;[apply P,K,V|apply Q,K,U].
Qed.
Lemma previous x n : distance x (N.succ n) -> 0<n -> exists y,distance y n.
Proof.
 destruct x as [s h]. cbn [distance fst snd]. intros (L&i&A&I&U&P) B.
 unfold finished in U,P. cbn [fst snd] in U,P. rewrite one_tick in U by apply challenge_stable.
 destruct (evaluate mc i 1 s) as [r [t f]] eqn:E.
 assert (C:r=TimeOut).
 { destruct (classical_dec (r=TimeOut)) as [Y|Y];[assumption|]. exfalso.
   assert (Y1:fst (evaluate mc i 1 s)<>TimeOut) by (rewrite E;exact Y).
   specialize (P 1 Y1);lia. }
 subst r. destruct (ongoing sub _ _ _ _ _ L A E) as [V W].
 exists (t,ffi_state_ffi_state f). split;[exact V|].
 exists f. split;[exact W|]. split;[reflexivity|]. split;[exact U|].
 intros k H. assert (D:N.succ n<=N.succ k).
 { apply P. rewrite one_tick by apply challenge_stable. rewrite E. exact H. }
 lia.
Qed.
End Time.
