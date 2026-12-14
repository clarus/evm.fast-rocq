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
Lemma code_attempt_l1 : FLOOKUP installed (strlit "attempt_l1")=binding guestFn_attempt_l1.
Proof. exact (eq_refl (binding guestFn_attempt_l1) <: FLOOKUP installed (strlit "attempt_l1")=binding guestFn_attempt_l1). Qed.
Lemma code_attempt_l2 : FLOOKUP installed (strlit "attempt_l2")=binding guestFn_attempt_l2.
Proof. exact (eq_refl (binding guestFn_attempt_l2) <: FLOOKUP installed (strlit "attempt_l2")=binding guestFn_attempt_l2). Qed.
Lemma code_attempt_l3 : FLOOKUP installed (strlit "attempt_l3")=binding guestFn_attempt_l3.
Proof. exact (eq_refl (binding guestFn_attempt_l3) <: FLOOKUP installed (strlit "attempt_l3")=binding guestFn_attempt_l3). Qed.
Lemma code_attempt_l4 : FLOOKUP installed (strlit "attempt_l4")=binding guestFn_attempt_l4.
Proof. exact (eq_refl (binding guestFn_attempt_l4) <: FLOOKUP installed (strlit "attempt_l4")=binding guestFn_attempt_l4). Qed.
Lemma code_attempt_l5 : FLOOKUP installed (strlit "attempt_l5")=binding guestFn_attempt_l5.
Proof. exact (eq_refl (binding guestFn_attempt_l5) <: FLOOKUP installed (strlit "attempt_l5")=binding guestFn_attempt_l5). Qed.
Lemma code_attempt_l6 : FLOOKUP installed (strlit "attempt_l6")=binding guestFn_attempt_l6.
Proof. exact (eq_refl (binding guestFn_attempt_l6) <: FLOOKUP installed (strlit "attempt_l6")=binding guestFn_attempt_l6). Qed.
Lemma code_attempt_l7 : FLOOKUP installed (strlit "attempt_l7")=binding guestFn_attempt_l7.
Proof. exact (eq_refl (binding guestFn_attempt_l7) <: FLOOKUP installed (strlit "attempt_l7")=binding guestFn_attempt_l7). Qed.
Lemma code_validate_header : FLOOKUP installed (strlit "validate_header")=binding guestFn_validate_header.
Proof. exact (eq_refl (binding guestFn_validate_header) <: FLOOKUP installed (strlit "validate_header")=binding guestFn_validate_header). Qed.
Lemma code_header_hash : FLOOKUP installed (strlit "header_hash")=binding guestFn_header_hash.
Proof. exact (eq_refl (binding guestFn_header_hash) <: FLOOKUP installed (strlit "header_hash")=binding guestFn_header_hash). Qed.
Lemma code_check_gas_limit : FLOOKUP installed (strlit "check_gas_limit")=binding guestFn_check_gas_limit.
Proof. exact (eq_refl (binding guestFn_check_gas_limit) <: FLOOKUP installed (strlit "check_gas_limit")=binding guestFn_check_gas_limit). Qed.
Lemma code_is_valid_versioned_hashes : FLOOKUP installed (strlit "is_valid_versioned_hashes")=binding guestFn_is_valid_versioned_hashes.
Proof. exact (eq_refl (binding guestFn_is_valid_versioned_hashes) <: FLOOKUP installed (strlit "is_valid_versioned_hashes")=binding guestFn_is_valid_versioned_hashes). Qed.
Lemma code_decode_transaction : FLOOKUP installed (strlit "decode_transaction")=binding guestFn_decode_transaction.
Proof. exact (eq_refl (binding guestFn_decode_transaction) <: FLOOKUP installed (strlit "decode_transaction")=binding guestFn_decode_transaction). Qed.
Lemma code_decode_transaction_rlp : FLOOKUP installed (strlit "decode_transaction_rlp")=binding guestFn_decode_transaction_rlp.
Proof. exact (eq_refl (binding guestFn_decode_transaction_rlp) <: FLOOKUP installed (strlit "decode_transaction_rlp")=binding guestFn_decode_transaction_rlp). Qed.
Lemma code_decode_access_list : FLOOKUP installed (strlit "decode_access_list")=binding guestFn_decode_access_list.
Proof. exact (eq_refl (binding guestFn_decode_access_list) <: FLOOKUP installed (strlit "decode_access_list")=binding guestFn_decode_access_list). Qed.
Lemma code_decode_authorizations : FLOOKUP installed (strlit "decode_authorizations")=binding guestFn_decode_authorizations.
Proof. exact (eq_refl (binding guestFn_decode_authorizations) <: FLOOKUP installed (strlit "decode_authorizations")=binding guestFn_decode_authorizations). Qed.
Lemma code_decode_blob_hashes : FLOOKUP installed (strlit "decode_blob_hashes")=binding guestFn_decode_blob_hashes.
Proof. exact (eq_refl (binding guestFn_decode_blob_hashes) <: FLOOKUP installed (strlit "decode_blob_hashes")=binding guestFn_decode_blob_hashes). Qed.
Lemma code_tx_fixed_bytes : FLOOKUP installed (strlit "tx_fixed_bytes")=binding guestFn_tx_fixed_bytes.
Proof. exact (eq_refl (binding guestFn_tx_fixed_bytes) <: FLOOKUP installed (strlit "tx_fixed_bytes")=binding guestFn_tx_fixed_bytes). Qed.
Lemma code_tx_scalar_word : FLOOKUP installed (strlit "tx_scalar_word")=binding guestFn_tx_scalar_word.
Proof. exact (eq_refl (binding guestFn_tx_scalar_word) <: FLOOKUP installed (strlit "tx_scalar_word")=binding guestFn_tx_scalar_word). Qed.
Lemma code_hdr_word_field : FLOOKUP installed (strlit "hdr_word_field")=binding guestFn_hdr_word_field.
Proof. exact (eq_refl (binding guestFn_hdr_word_field) <: FLOOKUP installed (strlit "hdr_word_field")=binding guestFn_hdr_word_field). Qed.
Lemma code_u256_from_be : FLOOKUP installed (strlit "u256_from_be")=binding guestFn_u256_from_be.
Proof. exact (eq_refl (binding guestFn_u256_from_be) <: FLOOKUP installed (strlit "u256_from_be")=binding guestFn_u256_from_be). Qed.
Lemma code_rlp_put_be : FLOOKUP installed (strlit "rlp_put_be")=binding guestFn_rlp_put_be.
Proof. exact (eq_refl (binding guestFn_rlp_put_be) <: FLOOKUP installed (strlit "rlp_put_be")=binding guestFn_rlp_put_be). Qed.
Lemma code_logs_bloom : FLOOKUP installed (strlit "logs_bloom")=binding guestFn_logs_bloom.
Proof. exact (eq_refl (binding guestFn_logs_bloom) <: FLOOKUP installed (strlit "logs_bloom")=binding guestFn_logs_bloom). Qed.
Lemma code_process_general_purpose_requests : FLOOKUP installed (strlit "process_general_purpose_requests")=binding guestFn_process_general_purpose_requests.
Proof. exact (eq_refl (binding guestFn_process_general_purpose_requests) <: FLOOKUP installed (strlit "process_general_purpose_requests")=binding guestFn_process_general_purpose_requests). Qed.
Lemma code_compute_requests_hash : FLOOKUP installed (strlit "compute_requests_hash")=binding guestFn_compute_requests_hash.
Proof. exact (eq_refl (binding guestFn_compute_requests_hash) <: FLOOKUP installed (strlit "compute_requests_hash")=binding guestFn_compute_requests_hash). Qed.
Lemma code_validate_block_access_list_gas_limit : FLOOKUP installed (strlit "validate_block_access_list_gas_limit")=binding guestFn_validate_block_access_list_gas_limit.
Proof. exact (eq_refl (binding guestFn_validate_block_access_list_gas_limit) <: FLOOKUP installed (strlit "validate_block_access_list_gas_limit")=binding guestFn_validate_block_access_list_gas_limit). Qed.
