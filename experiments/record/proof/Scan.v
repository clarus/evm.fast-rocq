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
From Candidate.Round Require Import Mapped Charge Buffers Ceiling Estimate Foundation Sweep.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FeeTable NarrowTable.
From Stdlib Require Import List.
Import ListNotations.
Definition baseTable := freshPrice (freshPrice (freshPrice (freshPrice
 (lookup prices) (strlit "memcpy") bufferTicks)
 (strlit "memzero") bufferTicks) (strlit "memeq") bufferTicks) (strlit "ceil_log2") 64.
Lemma base_ok : menu baseTable.
Proof.
 unfold baseTable. apply insert;[|exact cost_log]. apply insert;[|exact equal_cost].
 apply insert;[|exact zero_costs]. apply insert;[|exact copy_cost].
 unfold prices. rewrite <- NarrowTable.costs_checked. apply lookup_ok,from_sound,NarrowTable.refined_ok.
Qed.
Definition rates := Eval vm_compute in (List.map (sweep estimate FeeTable.ordering baseTable) planNames).
Lemma checked : List.map (sweep estimate FeeTable.ordering baseTable) planNames=rates.
Proof. vm_cast_no_check (eq_refl rates). Qed.
Definition basic := lookup (List.combine planNames rates).
Lemma basic_ok : menu basic.
Proof.
 eapply (record_menu estimate FeeTable.ordering planNames baseTable);[exact estimate_sound|exact base_ok|].
 unfold snapshot. rewrite checked;reflexivity.
Qed.
Set Printing Width 100000.
Set Printing Depth 100000.
Eval vm_compute in rates.
