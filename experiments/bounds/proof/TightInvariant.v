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
From Candidate Require Import History MemoryUse Orbit HostTrace TotalHost TightOrbit.
Section Time.
Context (sub : Submission) (z:riscv_state).
Let mc := machineConfig sub.
Implicit Types (s t:riscv_state) (io out:ffi_state HostMemory).

Definition restricted (x:riscv_state*HostMemory) n :=
 kept sub z (fst x) /\ total (snd x) /\ distance sub z x n.
Lemma unique x n m : restricted x n -> restricted x m -> n=m.
Proof. intros (_&_&P) (_&_&Q);exact (unique_distance _ _ _ _ _ P Q). Qed.
Lemma previous x n : restricted x (N.succ n) -> 0<n -> exists y,restricted y n.
Proof.
 destruct x as [s h]. cbn [restricted fst snd]. intros (R&T&L&i&A&I&U&P) B.
 unfold finished in U,P. fold mc in U,P. cbn [fst snd] in U,P. rewrite one_tick in U by apply challenge_stable.
 destruct (evaluate mc i 1 s) as [r [t f]] eqn:E.
 assert (C:r=TimeOut).
 { destruct (classical_dec (r=TimeOut)) as [Y|Y];[assumption|]. exfalso.
   assert (Y1:fst (evaluate mc i 1 s)<>TimeOut) by (rewrite E;exact Y).
   specialize (P 1 Y1);lia. }
 subst r. destruct (ongoing sub _ _ _ _ _ L A E) as [V W].
 change (total h) in T. change (ffi_state_ffi_state i=h) in I.
 rewrite <- I in T. destruct (TightOrbit.secure sub z _ _ _ _ R T A E) as [G Ht].
 exists (t,ffi_state_ffi_state f). split;[exact G|]. split;[exact Ht|]. split;[exact V|].
 exists f. split;[exact W|]. split;[reflexivity|]. split;[exact U|].
 intros k H. assert (D:N.succ n<=N.succ k).
 { apply P. rewrite one_tick by apply challenge_stable. rewrite E. exact H. }
 lia.
Qed.
End Time.
