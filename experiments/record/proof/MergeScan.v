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
From Candidate.Round Require Import Mapped Charge Progress Sweep Meter Quiet Rate Tables EncodeScan FieldScans BreakScan JumpCost JournalCost MergeCost.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FeeTable.
From Stdlib Require Import List.
Import ListNotations.
Definition mergedStart :=
 freshPrice (freshPrice (freshPrice (freshPrice (freshPrice (freshPrice (encoded) (strlit "fq_poly_submul") FieldScans.polyPrice) (strlit "fq12_mul") FieldScans.mulPrice) (strlit "encode_account") BreakScan.fee) (strlit "compute_jumpdests") JumpCost.fee) (strlit "state_restore") JournalCost.fee) (strlit "sort_elems") MergeCost.fee.
Lemma mergedStart_ok : free mergedStart.
Proof. unfold mergedStart.
 apply Meter.insert;[|exact MergeCost.cost].
 apply Meter.insert;[|exact JournalCost.cost].
 apply Meter.insert;[|exact JumpCost.cost].
 apply Meter.insert;[|exact BreakScan.cost].
 apply Meter.insert;[|exact FieldScans.mul].
 apply Meter.insert;[|exact FieldScans.sub].
 exact encoded_ok.
Qed.

Definition mergedVector := Eval vm_compute in (List.map (sweep Rate.rate FeeTable.ordering mergedStart) planNames).
Lemma mergedChecked : List.map (sweep Rate.rate FeeTable.ordering mergedStart) planNames=mergedVector.
Proof. vm_cast_no_check (eq_refl mergedVector). Qed.
Definition merged := Sweep.lookup (List.combine planNames mergedVector).
Lemma merged_ok : free merged.
Proof.
 eapply (Tables.record_menu Rate.rate FeeTable.ordering planNames mergedStart);[exact rate_ok|exact mergedStart_ok|].
 unfold snapshot. rewrite mergedChecked;reflexivity.
Qed.
Set Printing Width 100000.
Set Printing Depth 100000.
Eval vm_compute in mergedVector.
