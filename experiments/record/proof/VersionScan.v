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
From Candidate.Round Require Import Mapped Charge Progress Sweep Meter Quiet Rate Tables AccessScan GoodSteps Scalars TxLists TxPrice Versioned.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FeeTable.
From Stdlib Require Import List.
Import ListNotations.
Definition checkedTxStart :=
 freshPrice (freshPrice (freshPrice (freshPrice (freshPrice (freshPrice (freshPrice (freshPrice (freshPrice (allowed) (strlit "is_valid_versioned_hashes") Versioned.fee) (strlit "decode_transaction") TxPrice.fee) (strlit "decode_transaction_rlp") TxPrice.basePrice) (strlit "decode_authorizations") TxLists.authFee) (strlit "decode_access_list") TxLists.listFee) (strlit "decode_blob_hashes") (1+GoodSteps.slices+(1+2+(GoodSteps.keys+0)))) (strlit "tx_scalar_u256") TxLists.wideCost) (strlit "tx_scalar_word") Scalars.wordCost) (strlit "u256_from_be") Scalars.beCost.
Lemma checkedTxStart_ok : free checkedTxStart.
Proof. unfold checkedTxStart.
 apply Meter.insert;[|apply include;exact Scalars.from_be].
 apply Meter.insert;[|apply include;exact Scalars.scalar].
 apply Meter.insert;[|apply include;exact TxLists.scalar].
 apply Meter.insert;[|apply include;exact GoodSteps.hashes].
 apply Meter.insert;[|apply include;exact TxLists.access].
 apply Meter.insert;[|apply include;exact TxLists.auth].
 apply Meter.insert;[|apply include;exact TxPrice.base].
 apply Meter.insert;[|apply include;exact TxPrice.cost].
 apply Meter.insert;[|apply include;exact Versioned.cost].
 exact allowed_ok.
Qed.

Definition checkedTxVector := Eval vm_compute in (List.map (sweep Rate.rate FeeTable.ordering checkedTxStart) planNames).
Lemma checkedTxChecked : List.map (sweep Rate.rate FeeTable.ordering checkedTxStart) planNames=checkedTxVector.
Proof. vm_cast_no_check (eq_refl checkedTxVector). Qed.
Definition checkedTx := Sweep.lookup (List.combine planNames checkedTxVector).
Lemma checkedTx_ok : free checkedTx.
Proof.
 eapply (Tables.record_menu Rate.rate FeeTable.ordering planNames checkedTxStart);[exact rate_ok|exact checkedTxStart_ok|].
 unfold snapshot. rewrite checkedTxChecked;reflexivity.
Qed.
Set Printing Width 100000.
Set Printing Depth 100000.
Eval vm_compute in checkedTxVector.
