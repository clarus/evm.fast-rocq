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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances Cyclic .
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit CallProof SiteCheck SiteScan CellVars ScalarArgs FrameFields BitCount Length256 CountBits LoopCases PaintCode TailLimit TailTurns TailBounds.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
Implicit Types (e:exp 64) (xs:list instance) (fuel:nat).
Import Lexical.
Import LexicalScan.
Import asm panLang.
Implicit Types (i j k n:N).
Import CountVisit.
Implicit Types (id f:funname) (C:funname->list (exp 64)->bool).
Import SiteScan.
Import ScalarArgs.

Import WordData.
Import PaintCode.
Implicit Types (d:N).
Import TailLimit.
Import TailTurns.

Definition at_byte x := Op Add [ref x;ref ix].
Theorem memcpy_0 :times (at_fn guestFn_memcpy 0) (slots 32).
Proof.
 cbn [at_fn loops routine guestFn_memcpy panLang.body List.nth List.app].
 eapply (DispatchCount.stride _ _ (at_byte (strlit "dst")) 32).
 - unfold hi;lia.
 - apply Access.prefix,word_write,scalar_load.
 - apply (sum_shifts _ _ _ 0 32);[apply fixed_var|apply (shift_var _ _ 32)];vm_compute;reflexivity.
Qed.
Theorem memcpy_2 :times (at_fn guestFn_memcpy 2) (slots 8).
Proof.
 cbn [at_fn loops routine guestFn_memcpy panLang.body List.nth List.app].
 eapply (DispatchCount.stride _ _ (at_byte (strlit "dst")) 8).
 - unfold hi;lia.
 - apply Access.prefix,byte_write.
 - apply (sum_shifts _ _ _ 0 8);[apply fixed_var|apply (shift_var _ _ 8)];vm_compute;reflexivity.
Qed.
Theorem memzero_0 :times (at_fn guestFn_memzero 0) (slots 32).
Proof.
 cbn [at_fn loops routine guestFn_memzero panLang.body List.nth List.app].
 eapply (DispatchCount.stride _ _ (at_byte (strlit "dst")) 32).
 - unfold hi;lia.
 - apply Access.prefix,word_write,scalar_const.
 - apply (sum_shifts _ _ _ 0 32);[apply fixed_var|apply (shift_var _ _ 32)];vm_compute;reflexivity.
Qed.
Theorem memzero_2 :times (at_fn guestFn_memzero 2) (slots 8).
Proof.
 cbn [at_fn loops routine guestFn_memzero panLang.body List.nth List.app].
 eapply (DispatchCount.stride _ _ (at_byte (strlit "dst")) 8).
 - unfold hi;lia.
 - apply Access.prefix,byte_write.
 - apply (sum_shifts _ _ _ 0 8);[apply fixed_var|apply (shift_var _ _ 8)];vm_compute;reflexivity.
Qed.
Theorem memeq_0 :times (at_fn guestFn_memeq 0) (slots 32).
Proof.
 cbn [at_fn loops routine guestFn_memeq panLang.body List.nth List.app].
 eapply (DispatchCount.stride _ _ (at_byte (strlit "a")) 32).
 - unfold hi;lia.
 - apply Access.prefix,test_read,cmp_left,word_read.
 - apply (sum_shifts _ _ _ 0 32);[apply fixed_var|apply (shift_var _ _ 32)];vm_compute;reflexivity.
Qed.
Theorem memeq_2 :times (at_fn guestFn_memeq 2) (slots 8).
Proof.
 cbn [at_fn loops routine guestFn_memeq panLang.body List.nth List.app].
 eapply (DispatchCount.stride _ _ (at_byte (strlit "a")) 8).
 - unfold hi;lia.
 - apply Access.prefix,test_read,cmp_left,byte_read.
 - apply (sum_shifts _ _ _ 0 8);[apply fixed_var|apply (shift_var _ _ 8)];vm_compute;reflexivity.
Qed.
Theorem is_zero_bytes_0 :times (at_fn guestFn_is_zero_bytes 0) (slots 1).
Proof.
 cbn [at_fn loops routine guestFn_is_zero_bytes panLang.body List.nth List.app].
 eapply (DispatchCount.stride _ _ (at_byte (strlit "p")) 1).
 - unfold hi;lia.
 - apply Access.prefix,test_read,cmp_left,byte_read.
 - apply (sum_shifts _ _ _ 0 1);[apply fixed_var|apply (shift_var _ _ 1)];vm_compute;reflexivity.
Qed.
Definition sites:=[
 (at_fn guestFn_memcpy 0,slots 32);
 (at_fn guestFn_memcpy 1,3);
 (at_fn guestFn_memcpy 2,slots 8);
 (at_fn guestFn_memcpy 3,7);
 (at_fn guestFn_memzero 0,slots 32);
 (at_fn guestFn_memzero 1,3);
 (at_fn guestFn_memzero 2,slots 8);
 (at_fn guestFn_memzero 3,7);
 (at_fn guestFn_memeq 0,slots 32);
 (at_fn guestFn_memeq 1,3);
 (at_fn guestFn_memeq 2,slots 8);
 (at_fn guestFn_memeq 3,7);
 (at_fn guestFn_is_zero_bytes 0,slots 1)].
Theorem quotas:Population.lives sites.
Proof.
 constructor;[exact memcpy_0|].
 constructor;[exact TailBounds.memcpy_3|].
 constructor;[exact memcpy_2|].
 constructor;[exact TailBounds.memcpy_7|].
 constructor;[exact memzero_0|].
 constructor;[exact TailBounds.memzero_3|].
 constructor;[exact memzero_2|].
 constructor;[exact TailBounds.memzero_7|].
 constructor;[exact memeq_0|].
 constructor;[exact TailBounds.memeq_3|].
 constructor;[exact memeq_2|].
 constructor;[exact TailBounds.memeq_7|].
 constructor;[exact is_zero_bytes_0|constructor].
Qed.
