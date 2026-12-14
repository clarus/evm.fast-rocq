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
Lemma code_alloc : FLOOKUP installed (strlit "alloc")=binding guestFn_alloc.
Proof. exact (eq_refl (binding guestFn_alloc) <: FLOOKUP installed (strlit "alloc")=binding guestFn_alloc). Qed.
Lemma code_bswap64 : FLOOKUP installed (strlit "bswap64")=binding guestFn_bswap64.
Proof. exact (eq_refl (binding guestFn_bswap64) <: FLOOKUP installed (strlit "bswap64")=binding guestFn_bswap64). Qed.
Lemma code_trap_with : FLOOKUP installed (strlit "trap_with")=binding guestFn_trap_with.
Proof. exact (eq_refl (binding guestFn_trap_with) <: FLOOKUP installed (strlit "trap_with")=binding guestFn_trap_with). Qed.
Lemma code_memcpy : FLOOKUP installed (strlit "memcpy")=binding guestFn_memcpy.
Proof. exact (eq_refl (binding guestFn_memcpy) <: FLOOKUP installed (strlit "memcpy")=binding guestFn_memcpy). Qed.
Lemma code_memzero : FLOOKUP installed (strlit "memzero")=binding guestFn_memzero.
Proof. exact (eq_refl (binding guestFn_memzero) <: FLOOKUP installed (strlit "memzero")=binding guestFn_memzero). Qed.
Lemma code_memeq : FLOOKUP installed (strlit "memeq")=binding guestFn_memeq.
Proof. exact (eq_refl (binding guestFn_memeq) <: FLOOKUP installed (strlit "memeq")=binding guestFn_memeq). Qed.
