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
Ltac split_steps :=
  repeat match goal with
         | |- context [match ?x with _ => _ end] =>
             lazymatch x with
             | context [match _ with _ => _ end] => fail
             | _ => let E := fresh "E" in destruct x eqn:E
             end
         | |- context [if classical_dec ?p then _ else _] =>
             let E := fresh "E" in destruct (classical_dec p) as [E|E]
         end; cbn beta iota zeta.
Section Machine.
Context (sub : Submission).
Let mc := machineConfig sub.
Implicit Types (s t z:riscv_state) (io out:ffi_state HostMemory).
Definition recorded io := ffi_state_oracle io = sourceOracle.
Lemma retain io f x y out b : recorded io ->
 call_FFI io f x y = FFI_return out b -> recorded out.
Proof.
 intros O H. unfold call_FFI in H. destruct (negb _) in H.
 - destruct (ffi_state_oracle _ _ _ _ _) in H;[|discriminate H].
   destruct (_ =? _) in H;[|discriminate H]. injection H as H B;subst;exact O.
 - injection H as H B;subst;exact O.
Qed.
Lemma ongoing z s t io out : live z s -> recorded io ->
 One sub io s t out -> live z t /\ recorded out.
Proof.
 intros A B. change (evaluate_body (fun _ f m => (TimeOut,(m,f))) mc io s =
  (TimeOut,(t,out)) -> live z t /\ recorded out).
 unfold evaluate_body,apply_oracle. split_steps;intros J;try discriminate J;
 injection J as H K;subst t out.
 all: split.
 all: try exact B.
 all: try solve [eapply retain;[exact B|eassumption]].
 all: try solve [exact (live_cache z s (get_reg (target mc) s (ptr_reg mc)) (get_reg (target mc) s (len_reg mc)) 0 A)].
 all: try solve [apply live_ffi;assumption].
 pose proof (proj1 a) as Ok. change (EVERY riscvOk [s;riscvNext s;riscvNext s]=true) in Ok.
 apply EVERY_Forall in Ok. inversion Ok as [|? ? X More];subst. inversion More as [|? ? Y Z];subst. exact (live_next z s A X Y).
Qed.
End Machine.
