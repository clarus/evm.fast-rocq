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
From Candidate Require Import StepLink HostTrace.
Definition kept (sub:Submission) (z s:riscv_state) :=
 forall a,~programDomain sub a -> riscv_state_MEM8 s a=riscv_state_MEM8 z a.
Section Orbit.
Context (sub : Submission).
Let mc := machineConfig sub.
Implicit Types (s t z:riscv_state) (io out:ffi_state HostMemory).
Lemma unchanged io l x y out b : recorded io ->
 call_FFI io (ExtCall l) x y = FFI_return out b -> y=b.
Proof.
 unfold recorded,call_FFI. intros E H. rewrite E in H. destruct (negb _) in H;[discriminate|injection H as P Q;assumption].
Qed.
Lemma store_back s x y :
 read_ffi_bytearrays mc s = (Some x, Some y) ->
 riscv_state_MEM8 (machineExtReturn s y)=riscv_state_MEM8 s.
Proof.
 unfold read_ffi_bytearrays. intro H. injection H as _ H.
 exact (identical _ _ _ _ _ H).
Qed.
Lemma secure z s t io out : kept sub z s -> framed (ffi_state_ffi_state io) -> recorded io ->
 One sub io s t out -> kept sub z t /\ framed (ffi_state_ffi_state out).
Proof.
 intros A B O. change (evaluate_body (fun _ f m => (TimeOut,(m,f))) mc io s =
  (TimeOut,(t,out)) -> kept sub z t /\ framed (ffi_state_ffi_state out)).
 unfold evaluate_body,apply_oracle. split_steps;intros J;try discriminate J;
 injection J as H K;subst t out.
 all: split.
 all: try exact B.
 all: try solve [eapply after_io;[exact O|exact B|eassumption]].
 all: try exact A.
 { intros x X. exact (eq_trans (proj2 a x X) (A x X)). }
 { pose proof (unchanged _ _ _ _ _ _ O E8) as U. subst l1.
   change (kept sub z (machineFfiInterference (names sub) (mmio_info mc) 0 (n2,(l0,s)))).
   unfold machineFfiInterference. cbv beta iota delta [fst snd]. match goal with |- context [match ?r with Some _ => _ | None => _ end] => change (r=None) in E4 end. rewrite E4.
   unfold kept. rewrite (store_back _ _ _ E5). exact A. }
 all: unfold machineFfiInterference; cbv beta iota delta [fst snd].
 all: match goal with
 | E4 : _ = Some ?v |- context [match ?r with Some _ => _ | None => _ end] =>
   change (r=Some v) in E4;rewrite E4
 end.
 all: unfold machineMmioReturn;destruct (bool_decide _);exact A.
Qed.
End Orbit.
