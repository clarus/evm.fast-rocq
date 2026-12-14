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
Lemma code_u256_add : FLOOKUP installed (strlit "u256_add")=binding guestFn_u256_add.
Proof. exact (eq_refl (binding guestFn_u256_add) <: FLOOKUP installed (strlit "u256_add")=binding guestFn_u256_add). Qed.
Lemma code_u256_sub : FLOOKUP installed (strlit "u256_sub")=binding guestFn_u256_sub.
Proof. exact (eq_refl (binding guestFn_u256_sub) <: FLOOKUP installed (strlit "u256_sub")=binding guestFn_u256_sub). Qed.
Lemma code_u256_add_carry : FLOOKUP installed (strlit "u256_add_carry")=binding guestFn_u256_add_carry.
Proof. exact (eq_refl (binding guestFn_u256_add_carry) <: FLOOKUP installed (strlit "u256_add_carry")=binding guestFn_u256_add_carry). Qed.
Lemma code_u256_lt : FLOOKUP installed (strlit "u256_lt")=binding guestFn_u256_lt.
Proof. exact (eq_refl (binding guestFn_u256_lt) <: FLOOKUP installed (strlit "u256_lt")=binding guestFn_u256_lt). Qed.
Lemma code_u256_is_zero : FLOOKUP installed (strlit "u256_is_zero")=binding guestFn_u256_is_zero.
Proof. exact (eq_refl (binding guestFn_u256_is_zero) <: FLOOKUP installed (strlit "u256_is_zero")=binding guestFn_u256_is_zero). Qed.
Lemma code_fq_mul : FLOOKUP installed (strlit "fq_mul")=binding guestFn_fq_mul.
Proof. exact (eq_refl (binding guestFn_fq_mul) <: FLOOKUP installed (strlit "fq_mul")=binding guestFn_fq_mul). Qed.
Lemma code_fq_inv : FLOOKUP installed (strlit "fq_inv")=binding guestFn_fq_inv.
Proof. exact (eq_refl (binding guestFn_fq_inv) <: FLOOKUP installed (strlit "fq_inv")=binding guestFn_fq_inv). Qed.
Lemma code_fq_sub : FLOOKUP installed (strlit "fq_sub")=binding guestFn_fq_sub.
Proof. exact (eq_refl (binding guestFn_fq_sub) <: FLOOKUP installed (strlit "fq_sub")=binding guestFn_fq_sub). Qed.
Lemma code_mod_half : FLOOKUP installed (strlit "mod_half")=binding guestFn_mod_half.
Proof. exact (eq_refl (binding guestFn_mod_half) <: FLOOKUP installed (strlit "mod_half")=binding guestFn_mod_half). Qed.
Lemma code_mod_sub : FLOOKUP installed (strlit "mod_sub")=binding guestFn_mod_sub.
Proof. exact (eq_refl (binding guestFn_mod_sub) <: FLOOKUP installed (strlit "mod_sub")=binding guestFn_mod_sub). Qed.
Lemma code_modinv_bin : FLOOKUP installed (strlit "modinv_bin")=binding guestFn_modinv_bin.
Proof. exact (eq_refl (binding guestFn_modinv_bin) <: FLOOKUP installed (strlit "modinv_bin")=binding guestFn_modinv_bin). Qed.
Lemma code_fq_poly_deg : FLOOKUP installed (strlit "fq_poly_deg")=binding guestFn_fq_poly_deg.
Proof. exact (eq_refl (binding guestFn_fq_poly_deg) <: FLOOKUP installed (strlit "fq_poly_deg")=binding guestFn_fq_poly_deg). Qed.
Lemma code_fq_poly_submul : FLOOKUP installed (strlit "fq_poly_submul")=binding guestFn_fq_poly_submul.
Proof. exact (eq_refl (binding guestFn_fq_poly_submul) <: FLOOKUP installed (strlit "fq_poly_submul")=binding guestFn_fq_poly_submul). Qed.
Lemma code_fq12_inv : FLOOKUP installed (strlit "fq12_inv")=binding guestFn_fq12_inv.
Proof. exact (eq_refl (binding guestFn_fq12_inv) <: FLOOKUP installed (strlit "fq12_inv")=binding guestFn_fq12_inv). Qed.
Lemma code_is_zero_bytes : FLOOKUP installed (strlit "is_zero_bytes")=binding guestFn_is_zero_bytes.
Proof. exact (eq_refl (binding guestFn_is_zero_bytes) <: FLOOKUP installed (strlit "is_zero_bytes")=binding guestFn_is_zero_bytes). Qed.
Lemma code_alloc : FLOOKUP installed (strlit "alloc")=binding guestFn_alloc.
Proof. exact (eq_refl (binding guestFn_alloc) <: FLOOKUP installed (strlit "alloc")=binding guestFn_alloc). Qed.
Lemma code_heap_mark : FLOOKUP installed (strlit "heap_mark")=binding guestFn_heap_mark.
Proof. exact (eq_refl (binding guestFn_heap_mark) <: FLOOKUP installed (strlit "heap_mark")=binding guestFn_heap_mark). Qed.
Lemma code_heap_release : FLOOKUP installed (strlit "heap_release")=binding guestFn_heap_release.
Proof. exact (eq_refl (binding guestFn_heap_release) <: FLOOKUP installed (strlit "heap_release")=binding guestFn_heap_release). Qed.
Lemma code_memzero : FLOOKUP installed (strlit "memzero")=binding guestFn_memzero.
Proof. exact (eq_refl (binding guestFn_memzero) <: FLOOKUP installed (strlit "memzero")=binding guestFn_memzero). Qed.
Lemma code_memcpy : FLOOKUP installed (strlit "memcpy")=binding guestFn_memcpy.
Proof. exact (eq_refl (binding guestFn_memcpy) <: FLOOKUP installed (strlit "memcpy")=binding guestFn_memcpy). Qed.
