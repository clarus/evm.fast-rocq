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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances Cyclic BufferBlocks JournalStore JournalCost Protected Octets.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit CallProof SiteCheck SiteScan CellVars ScalarArgs FrameFields BitCount Length256 CountBits LoopCases PaintCode TailLimit TailTurns ByteRuns.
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
Import ByteRuns.
Theorem keccak256_0 :times (at_fn guestFn_keccak256 0) (slots 136).
Proof.
 cbn [at_fn loops routine guestFn_keccak256 panLang.body List.nth List.app].
 eapply (DispatchCount.stride _ _ (at_byte (strlit "p")) 136).
 - unfold hi;lia.
 - apply Access.prefix,BufferBlocks.k256.
 - apply (sum_shifts _ _ _ 0 136);[apply fixed_var|apply (shift_var _ _ 136)];vm_compute;reflexivity.
Qed.
Theorem sha256_0 :times (at_fn guestFn_sha256 0) (slots 64).
Proof.
 cbn [at_fn loops routine guestFn_sha256 panLang.body List.nth List.app].
 eapply (DispatchCount.stride _ _ (at_byte (strlit "p")) 64).
 - unfold hi;lia.
 - apply Access.prefix,BufferBlocks.s256.
 - apply (sum_shifts _ _ _ 0 64);[apply fixed_var|apply (shift_var _ _ 64)];vm_compute;reflexivity.
Qed.
Theorem ripemd160_0 :times (at_fn guestFn_ripemd160 0) (slots 64).
Proof.
 cbn [at_fn loops routine guestFn_ripemd160 panLang.body List.nth List.app].
 eapply (DispatchCount.stride _ _ (at_byte (strlit "p")) 64).
 - unfold hi;lia.
 - apply Access.prefix,BufferBlocks.r160.
 - apply (sum_shifts _ _ _ 0 64);[apply fixed_var|apply (shift_var _ _ 64)];vm_compute;reflexivity.
Qed.
Theorem rlp :times (at_fn guestFn_rlp_be_len 0) 8.
Proof.
 cbn [at_fn loops routine guestFn_rlp_be_len panLang.body List.nth List.app].
 eapply ranked. apply Octets.decreases;reflexivity.
Qed.
Theorem undo :times (at_fn guestFn_state_restore 0) (slots 32).
Proof.
 cbn [at_fn loops routine guestFn_state_restore panLang.body List.nth List.app].
 eapply ranked. eapply JournalCost.rank_journal.
 - eapply Protected.proof;[exact (proj2 JournalStore.intact)|vm_compute;reflexivity].
 - eapply Protected.proof;[exact (proj1 JournalStore.intact)|vm_compute;reflexivity].
 - apply JournalStore.read.
Qed.
