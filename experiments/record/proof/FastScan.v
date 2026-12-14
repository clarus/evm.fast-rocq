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
From Candidate.Round Require Import Mapped Charge Progress Sweep Meter Quiet Rate Tables FeeScan FastTaylor FastDivision.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FeeTable.
From Stdlib Require Import List.
Import ListNotations.
Definition fastStart :=
 freshPrice (freshPrice (freshPrice (billed) (strlit "u256_divmod") FastDivision.rate) (strlit "u256_div") FastDivision.price) (strlit "taylor_exponential") FastTaylor.fee.
Lemma fastStart_ok : free fastStart.
Proof. unfold fastStart.
 apply Meter.insert;[|apply include;exact FastTaylor.cost].
 apply Meter.insert;[|apply include;exact FastDivision.division].
 apply Meter.insert;[|apply include;exact FastDivision.divmod].
 exact billed_ok.
Qed.

Definition fastVector := Eval vm_compute in (List.map (sweep Rate.rate FeeTable.ordering fastStart) planNames).
Lemma fastChecked : List.map (sweep Rate.rate FeeTable.ordering fastStart) planNames=fastVector.
Proof. vm_cast_no_check (eq_refl fastVector). Qed.
Definition fast := lookup (List.combine planNames fastVector).
Lemma fast_ok : free fast.
Proof.
 eapply (Tables.record_menu Rate.rate FeeTable.ordering planNames fastStart);[exact rate_ok|exact fastStart_ok|].
 unfold snapshot. rewrite fastChecked;reflexivity.
Qed.
Set Printing Width 100000.
Set Printing Depth 100000.
Eval vm_compute in fastVector.
