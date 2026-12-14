From Galette Require Import Base Classical.
From Galette.HOL.src.n_bit Require Import words alignment.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From InitE.Guest Require Import Ast HostMemory GasLimit.
From InitE.InitE Require Import SourceSemantics Observations.
From Candidate Require Import Source Guest CertificateTable Events Body Guard Witness Scalar Counter Frame Caps.
From Candidate Require Import Loops Motion MotionProof ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import Tight.
Open Scope hol_string_scope.
Open Scope N_scope.
From Candidate.Round Require Import Mapped Charge Progress Affine Access Buffers WordData Contract Under Iteration CopySpan BufferPhases BufferTail Progressive AtZero.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Lemma reassociate p q h s :
 evaluate (Seq (Seq p q) h,s)=evaluate (Seq p (Seq q h),s).
Proof.
 rewrite evaluate_unfold,(evaluate_unfold (Seq p (Seq q h)));cbn [evaluate_body].
 rewrite !fix_clock_evaluate,(evaluate_unfold (Seq p q));cbn [evaluate_body];rewrite fix_clock_evaluate.
 destruct (evaluate (p,s)) as [[r|] u];[reflexivity|].
 rewrite (evaluate_unfold (Seq q h));cbn [evaluate_body];rewrite fix_clock_evaluate;reflexivity.
Qed.
Definition price := slots 8+7.
Lemma total a p q h x : charge_to a p -> charge_to a (While (chunk 8) q) ->
 motion unitUp lim q=Some false -> motion unitUp ix h=Some true ->
 motion unitUp lim h=Some false -> charge emptyTable h=Some 0 ->
 bound x 0 ->
 bound (Seq p (Seq (While (chunk 8) q) (Seq (While Body.remains h) x))) price.
Proof.
 intros P Q M I N Z B s C. rewrite <- reassociate.
 unfold price. change 7 with (7+0).
 eapply (BufferTail.join a);[apply BufferPhases.chain;assumption| | |exact C|exact Logic.I].
 - eapply (Progressive.sequence _ (fun _=>True));[exact (bound_tail _ I N Z)|auto|apply forget;exact B].
 - intros t u E. destruct (AtZero.join _ _ _ _ E) as [v [_ F]]. exact (finished _ _ _ M F).
Qed.
Ltac pay :=
 lazymatch goal with
 | |- charge_to _ (While _ _) =>
   eapply BufferPhases.loop;[unfold hi;lia|
   eapply Access.prefix;first [apply byte_write|apply word_write;first [apply scalar_const|apply scalar_load]|
      apply test_read;apply cmp_left;first [apply word_read|apply byte_read]]|
   reflexivity|reflexivity|reflexivity|reflexivity]
 | |- charge_to _ (If _ _ _) => apply BufferPhases.choose;pay
 | |- charge_to _ (Seq _ _) => apply BufferPhases.chain;pay
 | |- charge_to _ (panLang.Return _) => apply BufferPhases.ending
 | |- charge_to _ Skip => apply no_op
 end.
Ltac prove x := apply Mapped.bind;eapply (total x);[pay|pay|reflexivity|reflexivity|reflexivity|reflexivity|apply leaf;exact I].
Theorem equal : callee equalName price.
Proof.
 eapply as_callee;[exact equal_binding|].
 cbn [routine guestFn_memeq body]. prove (strlit "a").
Qed.
Theorem copy : callee copyName price.
Proof.
 eapply as_callee;[exact copy_binding|].
 cbn [routine guestFn_memcpy body]. prove (strlit "dst").
Qed.
Theorem zero : callee zeroName price.
Proof.
 eapply as_callee;[exact zero_binding|].
 cbn [routine guestFn_memzero body]. prove (strlit "dst").
Qed.
Eval vm_compute in price.
