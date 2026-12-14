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
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src Require Import rich_list.
From Galette.cakeml.misc Require Import misc.
From InitE.Guest Require Import ByteCodec.
From Candidate Require Import StepLink.
Lemma member n i : i<n -> In i (COUNT_LIST n).
Proof. rewrite COUNT_LIST_GENLIST, In_GENLIST_iff. intro H. exists i;auto. Qed.
Definition framed (h:HostMemory) := forall a,~submissionSharedDomain a -> h a=None.
Lemma mapped_outside host op x y h b :
 framed host -> sharedOracle op host x y=Oracle_return h b -> framed h.
Proof.
 intros M H. destruct op;unfold sharedOracle in H.
 - destruct (readHost _ _) in H;[injection H as P Q;subst;assumption|discriminate].
 - destruct (EVERY _ _) eqn:E in H;[|discriminate]. injection H as P Q. subst.
   intros a A. cbv zeta.
   destruct (_ && _) eqn:D;[|apply M;exact A].
   rewrite Bool.andb_true_iff in D. destruct D as [_ W]. rewrite N.ltb_lt in W.
   apply EVERY_Forall in E. rewrite Forall_forall in E. specialize (E _ (member _ _ W)).
   let a0 := constr:(wordOfLeBytes (DROP (LENGTH b - 8) b)) in change (match host (a0 + n2w (w2n (a - a0)))%w with Some _ => true | None => false end=true) in E. rewrite n2w_w2n,WORD_ADD_COMM,WORD_SUB_ADD,(M a A) in E. discriminate.
Qed.
Lemma after_io (io out:ffi_state HostMemory) f x y b :
 recorded io -> framed (ffi_state_ffi_state io) ->
 call_FFI io f x y = FFI_return out b -> framed (ffi_state_ffi_state out).
Proof.
 unfold recorded,call_FFI. intros E F H. rewrite E in H.
 destruct (negb _) in H;[|injection H as P Q;subst;assumption].
 destruct (sourceOracle _ _ _ _) eqn:R in H;[|discriminate].
 destruct (_ =? _) in H;[|discriminate]. injection H as P Q. subst.
 destruct f;[discriminate R|eapply mapped_outside;[exact F|exact R]].
Qed.
Lemma identical (p:word 64 -> Prop) (m:word 64 -> word 8) n a l :
 read_bytearray a n (fun x=>if classical_dec (p x) then Some (m x) else None)=Some l ->
 writeBytearray a l m=m.
Proof.
 revert a l. induction n using N.peano_ind;intros a l H.
 - injection H as <-. reflexivity.
 - rewrite (proj2 (read_bytearray_def _ _ n)) in H.
   destruct (classical_dec (p a));[|discriminate].
   destruct (read_bytearray _ _ _) as [xs|] eqn:E in H;[|discriminate].
   injection H as <-. cbn [writeBytearray]. rewrite (IHn _ _ E).
   apply functional_extensionality;intro u. destruct (bool_decide _) eqn:A;[apply bool_decide_spec in A;congruence|reflexivity].
Qed.
