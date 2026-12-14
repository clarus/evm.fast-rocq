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
From Candidate Require NarrowTable.
From Candidate.Round Require Import Mapped Charge Progress Affine Access Buffers Ceiling Estimate.
From Stdlib Require Import List.
Import ListNotations.
Local Opaque installed ordinaryDomain.
Definition prices : list (funname * option N) := List.combine planNames NarrowTable.detail.
Lemma old_price f b i : nth_error prices i=Some (f,Some b) -> callee f b.
Proof.
 intros H. exact (from_sound _ NarrowTable.refined_ok _ _
 (from_vector planNames NarrowTable.refined NarrowTable.detail _ _
   NarrowTable.costs_checked (nth_error_In _ _ H))).
Qed.
Lemma priced_alloc : callee (strlit "alloc") 2.
Proof. apply (old_price _ _ 2%nat). vm_compute; reflexivity. Qed.
Lemma priced_heap_mark : callee (strlit "heap_mark") 0.
Proof. apply (old_price _ _ 3%nat). vm_compute; reflexivity. Qed.
Lemma priced_heap_release : callee (strlit "heap_release") 0.
Proof. apply (old_price _ _ 4%nat). vm_compute; reflexivity. Qed.
Lemma priced_max : callee (strlit "max") 0.
Proof. apply (old_price _ _ 27%nat). vm_compute; reflexivity. Qed.
Lemma priced_sha256_pair : callee (strlit "sha256_pair") 0.
Proof. apply (old_price _ _ 88%nat). vm_compute; reflexivity. Qed.
Lemma priced_st_le64 : callee (strlit "st_le64") 2.
Proof. apply (old_price _ _ 21%nat). vm_compute; reflexivity. Qed.
Definition foundation : Table := (freshPrice (freshPrice (freshPrice (freshPrice (freshPrice (freshPrice (freshPrice (freshPrice (freshPrice (freshPrice (fun _:funname=>@None N) (strlit "alloc") 2) (strlit "heap_mark") 0) (strlit "heap_release") 0) (strlit "max") 0) (strlit "sha256_pair") 0) (strlit "st_le64") 2) (strlit "memcpy") bufferTicks) (strlit "memzero") bufferTicks) (strlit "memeq") bufferTicks) (strlit "ceil_log2") 64).
Lemma foundation_ok : menu foundation.
Proof. unfold foundation.
 apply insert;[|exact cost_log].
 apply insert;[|exact equal_cost].
 apply insert;[|exact zero_costs].
 apply insert;[|exact copy_cost].
 apply insert;[|exact priced_st_le64].
 apply insert;[|exact priced_sha256_pair].
 apply insert;[|exact priced_max].
 apply insert;[|exact priced_heap_release].
 apply insert;[|exact priced_heap_mark].
 apply insert;[|exact priced_alloc].
 exact Charge.empty.
Qed.
