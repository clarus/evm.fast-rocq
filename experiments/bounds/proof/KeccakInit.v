From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Body.
Open Scope N_scope.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guard.
From Candidate Require Import Source Guest CertificateTable Events.
Open Scope hol_string_scope.
From Candidate Require Import Witness Scalar Counter Frame Caps.
From Candidate Require Import Gas Loops Motion ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import InputCopy InputLoop OutputCode.
From Candidate Require Import MotionProof BufferCost DynCost InferPrice PhaseTable ParseCost.
From Candidate Require Import LogicShell.
Lemma f_code : FLOOKUP installed (strlit "keccak_f1600")=binding guestFn_keccak_f1600.
Proof. exact (eq_refl (binding guestFn_keccak_f1600) <: FLOOKUP installed (strlit "keccak_f1600")=binding guestFn_keccak_f1600). Qed.
Lemma absorb_code : FLOOKUP installed (strlit "keccak_absorb_block")=binding guestFn_keccak_absorb_block.
Proof. exact (eq_refl (binding guestFn_keccak_absorb_block) <: FLOOKUP installed (strlit "keccak_absorb_block")=binding guestFn_keccak_absorb_block). Qed.
Local Opaque installed.
Definition blank : Table := fun _ => None.
Definition ftable := put blank (strlit "keccak_f1600") 24.
Definition atable := put ftable (strlit "keccak_absorb_block") 42.
Section LocalBounds.
Context {F : Type}.
Lemma b_sound : @Sound F installed blank.
Proof. intros f n H;discriminate H. Qed.
Theorem permutation : @Cost F installed (routine guestFn_keccak_f1600) 24.
Proof.
 cbn [routine guestFn_keccak_f1600 body]. do 25 apply dec_bound.
 apply initialize. change 24 with (24+0).
 apply after;[|apply (charge_sound installed _ b_sound);reflexivity].
 apply (line _ 24 1 _ 0);[reflexivity|reflexivity|vm_compute;reflexivity|].
 apply (charge_sound installed _ b_sound);reflexivity.
Qed.
Lemma ftable_ok : @Sound F installed ftable.
Proof. exact (put_sound _ _ _ _ b_sound f_code permutation). Qed.
Theorem absorb : @Cost F installed (routine guestFn_keccak_absorb_block) 42.
Proof.
 cbn [routine guestFn_keccak_absorb_block body]. apply initialize.
 change 42 with (17+25). apply after.
 - apply LogicShell.branch; apply (line _ 136 8 _ 0);
    first [reflexivity|apply (charge_sound installed _ b_sound);reflexivity].
 - apply (charge_sound installed _ ftable_ok). reflexivity.
Qed.
Lemma atable_ok : @Sound F installed atable.
Proof. exact (put_sound _ _ _ _ ftable_ok absorb_code absorb). Qed.
End LocalBounds.
