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
Lemma code_bls_fp_lt_raw : FLOOKUP installed (strlit "bls_fp_lt_raw")=binding guestFn_bls_fp_lt_raw.
Proof. exact (eq_refl (binding guestFn_bls_fp_lt_raw) <: FLOOKUP installed (strlit "bls_fp_lt_raw")=binding guestFn_bls_fp_lt_raw). Qed.
Lemma code_bls_fp_add_raw : FLOOKUP installed (strlit "bls_fp_add_raw")=binding guestFn_bls_fp_add_raw.
Proof. exact (eq_refl (binding guestFn_bls_fp_add_raw) <: FLOOKUP installed (strlit "bls_fp_add_raw")=binding guestFn_bls_fp_add_raw). Qed.
Lemma code_bls_fp_sub_raw : FLOOKUP installed (strlit "bls_fp_sub_raw")=binding guestFn_bls_fp_sub_raw.
Proof. exact (eq_refl (binding guestFn_bls_fp_sub_raw) <: FLOOKUP installed (strlit "bls_fp_sub_raw")=binding guestFn_bls_fp_sub_raw). Qed.
Lemma code_bls_fp_shr1 : FLOOKUP installed (strlit "bls_fp_shr1")=binding guestFn_bls_fp_shr1.
Proof. exact (eq_refl (binding guestFn_bls_fp_shr1) <: FLOOKUP installed (strlit "bls_fp_shr1")=binding guestFn_bls_fp_shr1). Qed.
Lemma code_bls_fp_half_can : FLOOKUP installed (strlit "bls_fp_half_can")=binding guestFn_bls_fp_half_can.
Proof. exact (eq_refl (binding guestFn_bls_fp_half_can) <: FLOOKUP installed (strlit "bls_fp_half_can")=binding guestFn_bls_fp_half_can). Qed.
