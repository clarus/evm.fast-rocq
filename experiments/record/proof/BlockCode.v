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
Lemma code_rlp_be_len : FLOOKUP installed (strlit "rlp_be_len")=binding guestFn_rlp_be_len.
Proof. exact (eq_refl (binding guestFn_rlp_be_len) <: FLOOKUP installed (strlit "rlp_be_len")=binding guestFn_rlp_be_len). Qed.
Lemma code_key_to_nibbles : FLOOKUP installed (strlit "key_to_nibbles")=binding guestFn_key_to_nibbles.
Proof. exact (eq_refl (binding guestFn_key_to_nibbles) <: FLOOKUP installed (strlit "key_to_nibbles")=binding guestFn_key_to_nibbles). Qed.
Lemma code_nibble_list_to_compact : FLOOKUP installed (strlit "nibble_list_to_compact")=binding guestFn_nibble_list_to_compact.
Proof. exact (eq_refl (binding guestFn_nibble_list_to_compact) <: FLOOKUP installed (strlit "nibble_list_to_compact")=binding guestFn_nibble_list_to_compact). Qed.
Lemma code_common_prefix_length : FLOOKUP installed (strlit "common_prefix_length")=binding guestFn_common_prefix_length.
Proof. exact (eq_refl (binding guestFn_common_prefix_length) <: FLOOKUP installed (strlit "common_prefix_length")=binding guestFn_common_prefix_length). Qed.
Lemma code_compute_jumpdests : FLOOKUP installed (strlit "compute_jumpdests")=binding guestFn_compute_jumpdests.
Proof. exact (eq_refl (binding guestFn_compute_jumpdests) <: FLOOKUP installed (strlit "compute_jumpdests")=binding guestFn_compute_jumpdests). Qed.
Lemma code_keccak256 : FLOOKUP installed (strlit "keccak256")=binding guestFn_keccak256.
Proof. exact (eq_refl (binding guestFn_keccak256) <: FLOOKUP installed (strlit "keccak256")=binding guestFn_keccak256). Qed.
Lemma code_keccak_absorb_block : FLOOKUP installed (strlit "keccak_absorb_block")=binding guestFn_keccak_absorb_block.
Proof. exact (eq_refl (binding guestFn_keccak_absorb_block) <: FLOOKUP installed (strlit "keccak_absorb_block")=binding guestFn_keccak_absorb_block). Qed.
Lemma code_sha256 : FLOOKUP installed (strlit "sha256")=binding guestFn_sha256.
Proof. exact (eq_refl (binding guestFn_sha256) <: FLOOKUP installed (strlit "sha256")=binding guestFn_sha256). Qed.
Lemma code_sha256_block : FLOOKUP installed (strlit "sha256_block")=binding guestFn_sha256_block.
Proof. exact (eq_refl (binding guestFn_sha256_block) <: FLOOKUP installed (strlit "sha256_block")=binding guestFn_sha256_block). Qed.
Lemma code_ripemd160 : FLOOKUP installed (strlit "ripemd160")=binding guestFn_ripemd160.
Proof. exact (eq_refl (binding guestFn_ripemd160) <: FLOOKUP installed (strlit "ripemd160")=binding guestFn_ripemd160). Qed.
Lemma code_ripemd160_block : FLOOKUP installed (strlit "ripemd160_block")=binding guestFn_ripemd160_block.
Proof. exact (eq_refl (binding guestFn_ripemd160_block) <: FLOOKUP installed (strlit "ripemd160_block")=binding guestFn_ripemd160_block). Qed.
Lemma code_add_to_bloom : FLOOKUP installed (strlit "add_to_bloom")=binding guestFn_add_to_bloom.
Proof. exact (eq_refl (binding guestFn_add_to_bloom) <: FLOOKUP installed (strlit "add_to_bloom")=binding guestFn_add_to_bloom). Qed.
Lemma code_rlp_item_header : FLOOKUP installed (strlit "rlp_item_header")=binding guestFn_rlp_item_header.
Proof. exact (eq_refl (binding guestFn_rlp_item_header) <: FLOOKUP installed (strlit "rlp_item_header")=binding guestFn_rlp_item_header). Qed.
Lemma code_rlp_read_length : FLOOKUP installed (strlit "rlp_read_length")=binding guestFn_rlp_read_length.
Proof. exact (eq_refl (binding guestFn_rlp_read_length) <: FLOOKUP installed (strlit "rlp_read_length")=binding guestFn_rlp_read_length). Qed.
Lemma code_rlp_fail : FLOOKUP installed (strlit "rlp_fail")=binding guestFn_rlp_fail.
Proof. exact (eq_refl (binding guestFn_rlp_fail) <: FLOOKUP installed (strlit "rlp_fail")=binding guestFn_rlp_fail). Qed.
Lemma code_scratch_alloc : FLOOKUP installed (strlit "scratch_alloc")=binding guestFn_scratch_alloc.
Proof. exact (eq_refl (binding guestFn_scratch_alloc) <: FLOOKUP installed (strlit "scratch_alloc")=binding guestFn_scratch_alloc). Qed.
Lemma code__rlp_validate_items_body : FLOOKUP installed (strlit "_rlp_validate_items_body")=binding guestFn__rlp_validate_items_body.
Proof. exact (eq_refl (binding guestFn__rlp_validate_items_body) <: FLOOKUP installed (strlit "_rlp_validate_items_body")=binding guestFn__rlp_validate_items_body). Qed.
Lemma code_rlp_list_count : FLOOKUP installed (strlit "rlp_list_count")=binding guestFn_rlp_list_count.
Proof. exact (eq_refl (binding guestFn_rlp_list_count) <: FLOOKUP installed (strlit "rlp_list_count")=binding guestFn_rlp_list_count). Qed.
Lemma code_rlp_item_total : FLOOKUP installed (strlit "rlp_item_total")=binding guestFn_rlp_item_total.
Proof. exact (eq_refl (binding guestFn_rlp_item_total) <: FLOOKUP installed (strlit "rlp_item_total")=binding guestFn_rlp_item_total). Qed.
Lemma code_rlp_validate_items : FLOOKUP installed (strlit "rlp_validate_items")=binding guestFn_rlp_validate_items.
Proof. exact (eq_refl (binding guestFn_rlp_validate_items) <: FLOOKUP installed (strlit "rlp_validate_items")=binding guestFn_rlp_validate_items). Qed.
Lemma code_decode_header : FLOOKUP installed (strlit "decode_header")=binding guestFn_decode_header.
Proof. exact (eq_refl (binding guestFn_decode_header) <: FLOOKUP installed (strlit "decode_header")=binding guestFn_decode_header). Qed.
Lemma code_validate_headers : FLOOKUP installed (strlit "validate_headers")=binding guestFn_validate_headers.
Proof. exact (eq_refl (binding guestFn_validate_headers) <: FLOOKUP installed (strlit "validate_headers")=binding guestFn_validate_headers). Qed.
Lemma code_nodedb_build : FLOOKUP installed (strlit "nodedb_build")=binding guestFn_nodedb_build.
Proof. exact (eq_refl (binding guestFn_nodedb_build) <: FLOOKUP installed (strlit "nodedb_build")=binding guestFn_nodedb_build). Qed.
