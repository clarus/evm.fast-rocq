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
From Candidate.Round Require Import Mapped Charge Progress Affine Access PairInput Nibbles MoreCode IndexCode SliceScan Static LinkPrice Meter Quiet Rate Attach.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Lemma first : callee (strlit "htab_first_diff") (slots 1*9).
Proof.
 eapply as_callee;[exact code_htab_first_diff|].
 cbn [routine guestFn_htab_first_diff body]. apply Mapped.bind.
 eapply relax;[eapply Mapped.chain;[|apply leaf;exact I]|].
 - eapply (Nibbles.progress _ _ _ _ 1 8); [unfold hi;lia|
    apply declare_read,op_head,byte_read|reflexivity|reflexivity|Static.derive sliced_ok].
 - reflexivity.
Qed.
Theorem seek : child blank (strlit "htab_find_leaf") 31104957930.
Proof.
 eapply Meter.assign;[exact code_htab_find_leaf|].
 change (Meter.finite (routine guestFn_htab_find_leaf) 31104957930).
 cbn [routine guestFn_htab_find_leaf body].
 do 3 apply Quiet.dec.
 eapply Meter.widen;[eapply Quiet.seq;[exact (LinkPrice.cost false)|apply promote,leaf;exact I]|reflexivity].
Qed.
Definition initial := freshPrice (freshPrice path (strlit "htab_first_diff") (slots 1*9))
 (strlit "htab_find_leaf") 31104957930.
Theorem initial_ok : free initial.
Proof.
 apply Meter.insert;[apply existing,Charge.insert;[apply path_ok|exact first]|exact seek].
Qed.
Definition setCost : {b:N | Meter.finite (routine guestFn_htab_set) b}.
Proof.
 eexists. cbn [routine guestFn_htab_set body]. Rate.separate initial_ok. exact (LinkPrice.cost true).
Defined.
Definition fee := Eval vm_compute in proj1_sig setCost.
Theorem write : child blank (strlit "htab_set") fee.
Proof.
 eapply Meter.assign;[exact code_htab_set|].
 assert (B:proj1_sig setCost=fee) by (vm_cast_no_check (eq_refl fee)).
 rewrite <- B;exact (proj2_sig setCost).
Qed.
Definition hashes := freshPrice initial (strlit "htab_set") fee.
Lemma hashes_ok : free hashes.
Proof. exact (Meter.insert _ _ _ _ initial_ok write). Qed.
Eval vm_compute in fee.
