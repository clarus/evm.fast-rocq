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
From InitE.InitE Require Import Parameters.
From Candidate Require Import HostTrace MemoryUse.
Definition total (h:HostMemory) :=
 framed h /\ forall a,submissionSharedDomain a -> h a<>None.
Lemma full_start i : total (guestHostMemory i).
Proof.
 split;[apply initially|]. intros a D.
 unfold guestHostMemory;cbv zeta.
 destruct ((inputStart <=? w2n a) && (w2n a <? inputEnd)) eqn:E;[discriminate|].
 destruct ((outputStart <=? w2n a) && (w2n a <? outputEnd)) eqn:F;[discriminate|].
 destruct D as [H|H].
 - assert ((inputStart <=? w2n a) && (w2n a <? inputEnd)=true)
     by (rewrite Bool.andb_true_iff,N.leb_le,N.ltb_lt;exact H). congruence.
 - assert ((outputStart <=? w2n a) && (w2n a <? outputEnd)=true)
     by (rewrite Bool.andb_true_iff,N.leb_le,N.ltb_lt;exact H). congruence.
Qed.
Lemma mapped_inside host op x y h b :
 total host -> sharedOracle op host x y=Oracle_return h b -> total h.
Proof.
 intros [M U] H. split;[exact (mapped_outside _ _ _ _ _ _ M H)|].
 destruct op;unfold sharedOracle in H.
 - destruct (readHost _ _) in H;[injection H as P Q;subst;assumption|discriminate].
 - destruct (EVERY _ _) eqn:E in H;[|discriminate]. injection H as P Q. subst.
   intros a A. cbv zeta.
   destruct (_ && _) eqn:D;[|apply U;exact A].
   rewrite Bool.andb_true_iff in D. destruct D as [_ W]. rewrite N.ltb_lt in W.
   apply nth_error_Some. rewrite TAKE_firstn,firstn_length. rewrite LENGTH_length in W |- *. lia.
Qed.
Lemma after_io (io out:ffi_state HostMemory) f x y b :
 recorded io -> total (ffi_state_ffi_state io) ->
 call_FFI io f x y = FFI_return out b -> total (ffi_state_ffi_state out).
Proof.
 unfold recorded,call_FFI. intros E F H. rewrite E in H.
 destruct (negb _) in H;[|injection H as P Q;subst;assumption].
 destruct (sourceOracle _ _ _ _) eqn:R in H;[|discriminate].
 destruct (_ =? _) in H;[|discriminate]. injection H as P Q. subst.
 destruct f;[discriminate R|eapply mapped_inside;[exact F|exact R]].
Qed.
