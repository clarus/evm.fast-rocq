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
From Candidate.Round Require Import Mapped Charge Progress Sweep Meter Quiet Rate Tables VersionScan PutBytes.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FeeTable.
From Stdlib Require Import List.
Import ListNotations.
Definition encodedStart :=
 freshPrice (freshPrice (checkedTx) (strlit "rlp_encode_word") 18) (strlit "rlp_write_header") 18.
Lemma encodedStart_ok : free encodedStart.
Proof. unfold encodedStart.
 apply Meter.insert;[|apply include;exact PutBytes.header].
 apply Meter.insert;[|apply include;exact PutBytes.word].
 exact checkedTx_ok.
Qed.

Definition encodedVector := Eval vm_compute in (List.map (sweep Rate.rate FeeTable.ordering encodedStart) planNames).
Lemma encodedChecked : List.map (sweep Rate.rate FeeTable.ordering encodedStart) planNames=encodedVector.
Proof. vm_cast_no_check (eq_refl encodedVector). Qed.
Definition encoded := Sweep.lookup (List.combine planNames encodedVector).
Lemma encoded_ok : free encoded.
Proof.
 eapply (Tables.record_menu Rate.rate FeeTable.ordering planNames encodedStart);[exact rate_ok|exact encodedStart_ok|].
 unfold snapshot. rewrite encodedChecked;reflexivity.
Qed.
Set Printing Width 100000.
Set Printing Depth 100000.
Eval vm_compute in encodedVector.
