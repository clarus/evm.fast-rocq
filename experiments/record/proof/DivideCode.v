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
Lemma code_div64by32 : FLOOKUP installed (strlit "div64by32")=binding guestFn_div64by32.
Proof. exact (eq_refl (binding guestFn_div64by32) <: FLOOKUP installed (strlit "div64by32")=binding guestFn_div64by32). Qed.
Lemma code_digits_len : FLOOKUP installed (strlit "digits_len")=binding guestFn_digits_len.
Proof. exact (eq_refl (binding guestFn_digits_len) <: FLOOKUP installed (strlit "digits_len")=binding guestFn_digits_len). Qed.
Lemma code_digits_divmod : FLOOKUP installed (strlit "digits_divmod")=binding guestFn_digits_divmod.
Proof. exact (eq_refl (binding guestFn_digits_divmod) <: FLOOKUP installed (strlit "digits_divmod")=binding guestFn_digits_divmod). Qed.
Lemma code_u256_divmod : FLOOKUP installed (strlit "u256_divmod")=binding guestFn_u256_divmod.
Proof. exact (eq_refl (binding guestFn_u256_divmod) <: FLOOKUP installed (strlit "u256_divmod")=binding guestFn_u256_divmod). Qed.
Lemma code_u256_div : FLOOKUP installed (strlit "u256_div")=binding guestFn_u256_div.
Proof. exact (eq_refl (binding guestFn_u256_div) <: FLOOKUP installed (strlit "u256_div")=binding guestFn_u256_div). Qed.
Lemma code_u256_from_word : FLOOKUP installed (strlit "u256_from_word")=binding guestFn_u256_from_word.
Proof. exact (eq_refl (binding guestFn_u256_from_word) <: FLOOKUP installed (strlit "u256_from_word")=binding guestFn_u256_from_word). Qed.
Lemma code_u256_is_zero : FLOOKUP installed (strlit "u256_is_zero")=binding guestFn_u256_is_zero.
Proof. exact (eq_refl (binding guestFn_u256_is_zero) <: FLOOKUP installed (strlit "u256_is_zero")=binding guestFn_u256_is_zero). Qed.
Lemma code_u256_mul : FLOOKUP installed (strlit "u256_mul")=binding guestFn_u256_mul.
Proof. exact (eq_refl (binding guestFn_u256_mul) <: FLOOKUP installed (strlit "u256_mul")=binding guestFn_u256_mul). Qed.
Lemma code_mul64x64 : FLOOKUP installed (strlit "mul64x64")=binding guestFn_mul64x64.
Proof. exact (eq_refl (binding guestFn_mul64x64) <: FLOOKUP installed (strlit "mul64x64")=binding guestFn_mul64x64). Qed.
