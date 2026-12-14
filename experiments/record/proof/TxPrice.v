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
From Candidate.Round Require Import Mapped Charge Progress Static SliceScan CheckCode TxLists.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition baseRun : {b:N | callee (strlit "decode_transaction_rlp") b}.
Proof.
 eexists. eapply as_callee;[exact code_decode_transaction_rlp|]. cbn [routine guestFn_decode_transaction_rlp body].
 Static.derive sequences_ok.
Defined.
Definition basePrice := Eval vm_compute in proj1_sig baseRun.
Theorem base : callee (strlit "decode_transaction_rlp") basePrice.
Proof.
 assert (B:proj1_sig baseRun=basePrice) by (vm_cast_no_check (eq_refl basePrice)).
 rewrite <- B;exact (proj2_sig baseRun).
Qed.
Eval vm_compute in basePrice.
Definition rlp :=
 freshPrice (sequences) (strlit "decode_transaction_rlp") basePrice.
Lemma rlp_ok : menu rlp.
Proof. unfold rlp.
 apply insert;[|exact base].
 exact sequences_ok.
Qed.
Definition run : {b:N | callee (strlit "decode_transaction") b}.
Proof.
 eexists. eapply as_callee;[exact code_decode_transaction|]. cbn [routine guestFn_decode_transaction body].
 Static.derive rlp_ok.
Defined.
Definition fee := Eval vm_compute in proj1_sig run.
Theorem cost : callee (strlit "decode_transaction") fee.
Proof.
 assert (B:proj1_sig run=fee) by (vm_cast_no_check (eq_refl fee)).
 rewrite <- B;exact (proj2_sig run).
Qed.
Eval vm_compute in fee.
Definition transactions :=
 freshPrice (rlp) (strlit "decode_transaction") fee.
Lemma transactions_ok : menu transactions.
Proof. unfold transactions.
 apply insert;[|exact cost].
 exact rlp_ok.
Qed.
