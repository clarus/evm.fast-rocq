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
Lemma code_rlp_encode_word : FLOOKUP installed (strlit "rlp_encode_word")=binding guestFn_rlp_encode_word.
Proof. exact (eq_refl (binding guestFn_rlp_encode_word) <: FLOOKUP installed (strlit "rlp_encode_word")=binding guestFn_rlp_encode_word). Qed.
Lemma code_payload_header : FLOOKUP installed (strlit "payload_header")=binding guestFn_payload_header.
Proof. exact (eq_refl (binding guestFn_payload_header) <: FLOOKUP installed (strlit "payload_header")=binding guestFn_payload_header). Qed.
Lemma code_build_mpt_indexed : FLOOKUP installed (strlit "build_mpt_indexed")=binding guestFn_build_mpt_indexed.
Proof. exact (eq_refl (binding guestFn_build_mpt_indexed) <: FLOOKUP installed (strlit "build_mpt_indexed")=binding guestFn_build_mpt_indexed). Qed.
Lemma code_encode_withdrawal_rlp : FLOOKUP installed (strlit "encode_withdrawal_rlp")=binding guestFn_encode_withdrawal_rlp.
Proof. exact (eq_refl (binding guestFn_encode_withdrawal_rlp) <: FLOOKUP installed (strlit "encode_withdrawal_rlp")=binding guestFn_encode_withdrawal_rlp). Qed.
Lemma code_encode_header : FLOOKUP installed (strlit "encode_header")=binding guestFn_encode_header.
Proof. exact (eq_refl (binding guestFn_encode_header) <: FLOOKUP installed (strlit "encode_header")=binding guestFn_encode_header). Qed.
Lemma code_header_hash : FLOOKUP installed (strlit "header_hash")=binding guestFn_header_hash.
Proof. exact (eq_refl (binding guestFn_header_hash) <: FLOOKUP installed (strlit "header_hash")=binding guestFn_header_hash). Qed.
Lemma code_rlp_encode_bytes : FLOOKUP installed (strlit "rlp_encode_bytes")=binding guestFn_rlp_encode_bytes.
Proof. exact (eq_refl (binding guestFn_rlp_encode_bytes) <: FLOOKUP installed (strlit "rlp_encode_bytes")=binding guestFn_rlp_encode_bytes). Qed.
Lemma code_rlp_put_u256 : FLOOKUP installed (strlit "rlp_put_u256")=binding guestFn_rlp_put_u256.
Proof. exact (eq_refl (binding guestFn_rlp_put_u256) <: FLOOKUP installed (strlit "rlp_put_u256")=binding guestFn_rlp_put_u256). Qed.
Lemma code_encode_account : FLOOKUP installed (strlit "encode_account")=binding guestFn_encode_account.
Proof. exact (eq_refl (binding guestFn_encode_account) <: FLOOKUP installed (strlit "encode_account")=binding guestFn_encode_account). Qed.
Lemma code_logs_bloom : FLOOKUP installed (strlit "logs_bloom")=binding guestFn_logs_bloom.
Proof. exact (eq_refl (binding guestFn_logs_bloom) <: FLOOKUP installed (strlit "logs_bloom")=binding guestFn_logs_bloom). Qed.
