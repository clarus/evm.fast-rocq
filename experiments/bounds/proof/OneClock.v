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
Definition screen (r:machine_result*(riscv_state*ffi_state HostMemory)) :=
 (fst r,(fst (snd r),ffi_state_ffi_state (snd (snd r)))).
Section Erase.
Context (sub : Submission).
Let mc := machineConfig sub.
Implicit Types (s t z:riscv_state) (io out:ffi_state HostMemory).
Lemma histories s h l1 l2 :
 screen (evaluate mc (mk_ffi_state sourceOracle h l1) 1 s) =
 screen (evaluate mc (mk_ffi_state sourceOracle h l2) 1 s).
Proof.
 change (screen (evaluate_body (fun _ f m => (TimeOut,(m,f))) mc (mk_ffi_state sourceOracle h l1) s) =
         screen (evaluate_body (fun _ f m => (TimeOut,(m,f))) mc (mk_ffi_state sourceOracle h l2) s)).
 unfold evaluate_body,apply_oracle,call_FFI.
 cbn [ffi_state_oracle ffi_state_ffi_state].
 split_steps; reflexivity.
Qed.
Lemma no_history s io out : recorded io -> recorded out -> ffi_state_ffi_state io=ffi_state_ffi_state out ->
 screen (evaluate mc io 1 s) = screen (evaluate mc out 1 s).
Proof.
 destruct io as [o h l],out as [p h' l']. unfold recorded;cbn [ffi_state_oracle ffi_state_ffi_state].
 intros -> -> ->. apply histories.
Qed.
End Erase.
