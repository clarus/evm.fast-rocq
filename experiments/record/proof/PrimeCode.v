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
Lemma code_u256_add_carry : FLOOKUP installed (strlit "u256_add_carry")=binding guestFn_u256_add_carry.
Proof. exact (eq_refl (binding guestFn_u256_add_carry) <: FLOOKUP installed (strlit "u256_add_carry")=binding guestFn_u256_add_carry). Qed.
Lemma code_u256_sub : FLOOKUP installed (strlit "u256_sub")=binding guestFn_u256_sub.
Proof. exact (eq_refl (binding guestFn_u256_sub) <: FLOOKUP installed (strlit "u256_sub")=binding guestFn_u256_sub). Qed.
Lemma code_u256_lt : FLOOKUP installed (strlit "u256_lt")=binding guestFn_u256_lt.
Proof. exact (eq_refl (binding guestFn_u256_lt) <: FLOOKUP installed (strlit "u256_lt")=binding guestFn_u256_lt). Qed.
Lemma code_modinv_bin : FLOOKUP installed (strlit "modinv_bin")=binding guestFn_modinv_bin.
Proof. exact (eq_refl (binding guestFn_modinv_bin) <: FLOOKUP installed (strlit "modinv_bin")=binding guestFn_modinv_bin). Qed.
Lemma code_mod_half : FLOOKUP installed (strlit "mod_half")=binding guestFn_mod_half.
Proof. exact (eq_refl (binding guestFn_mod_half) <: FLOOKUP installed (strlit "mod_half")=binding guestFn_mod_half). Qed.
Lemma code_mod_sub : FLOOKUP installed (strlit "mod_sub")=binding guestFn_mod_sub.
Proof. exact (eq_refl (binding guestFn_mod_sub) <: FLOOKUP installed (strlit "mod_sub")=binding guestFn_mod_sub). Qed.
Lemma code_bls_fp_inv_raw : FLOOKUP installed (strlit "bls_fp_inv_raw")=binding guestFn_bls_fp_inv_raw.
Proof. exact (eq_refl (binding guestFn_bls_fp_inv_raw) <: FLOOKUP installed (strlit "bls_fp_inv_raw")=binding guestFn_bls_fp_inv_raw). Qed.
