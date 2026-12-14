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
From Galette.HOL.src.finite_maps Require Import alist.
From Candidate Require Import StepLink HostTrace Orbit TotalHost.
Section Orbit.
Context (sub : Submission).
Let mc := machineConfig sub.
Implicit Types (s t z:riscv_state) (io out:ffi_state HostMemory).
Lemma secure z s t io out : kept sub z s -> total (ffi_state_ffi_state io) -> recorded io ->
 One sub io s t out -> kept sub z t /\ total (ffi_state_ffi_state out).
Proof.
 intros A B O. change (evaluate_body (fun _ f m => (TimeOut,(m,f))) mc io s =
  (TimeOut,(t,out)) -> kept sub z t /\ total (ffi_state_ffi_state out)).
 unfold evaluate_body,apply_oracle. split_steps;intros J;try discriminate J;
 injection J as H K;subst t out.
 all: split.
 all: try exact B.
 all: try solve [eapply TotalHost.after_io;[exact O|exact B|eassumption]].
 all: try exact A.
 { intros x X. exact (eq_trans (proj2 a x X) (A x X)). }
 { pose proof (unchanged _ _ _ _ _ _ O E8) as U. subst l1.
   change (kept sub z (machineFfiInterference (names sub) (mmio_info mc) 0 (n2,(l0,s)))).
   unfold machineFfiInterference. cbv beta iota delta [fst snd]. match goal with |- context [match ?r with Some _ => _ | None => _ end] => change (r=None) in E4 end. rewrite E4.
   unfold kept. rewrite (store_back sub _ _ _ E5). exact A. }
 all: unfold machineFfiInterference; cbv beta iota delta [fst snd].
 all: match goal with
 | E4 : _ = Some ?v |- context [match ?r with Some _ => _ | None => _ end] =>
   change (r=Some v) in E4;rewrite E4
 end.
 all: unfold machineMmioReturn;destruct (bool_decide _);exact A.
Qed.
End Orbit.
