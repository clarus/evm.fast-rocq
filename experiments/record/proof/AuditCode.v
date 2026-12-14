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
Lemma code_htab_item : FLOOKUP installed (strlit "htab_item")=binding guestFn_htab_item.
Proof. exact (eq_refl (binding guestFn_htab_item) <: FLOOKUP installed (strlit "htab_item")=binding guestFn_htab_item). Qed.
Lemma code_htab_has : FLOOKUP installed (strlit "htab_has")=binding guestFn_htab_has.
Proof. exact (eq_refl (binding guestFn_htab_has) <: FLOOKUP installed (strlit "htab_has")=binding guestFn_htab_has). Qed.
Lemma code_htab_get : FLOOKUP installed (strlit "htab_get")=binding guestFn_htab_get.
Proof. exact (eq_refl (binding guestFn_htab_get) <: FLOOKUP installed (strlit "htab_get")=binding guestFn_htab_get). Qed.
Lemma code__resolve_step : FLOOKUP installed (strlit "_resolve_step")=binding guestFn__resolve_step.
Proof. exact (eq_refl (binding guestFn__resolve_step) <: FLOOKUP installed (strlit "_resolve_step")=binding guestFn__resolve_step). Qed.
Lemma code__decode_step : FLOOKUP installed (strlit "_decode_step")=binding guestFn__decode_step.
Proof. exact (eq_refl (binding guestFn__decode_step) <: FLOOKUP installed (strlit "_decode_step")=binding guestFn__decode_step). Qed.
Lemma code__decode_witness_node_mpt : FLOOKUP installed (strlit "_decode_witness_node_mpt")=binding guestFn__decode_witness_node_mpt.
Proof. exact (eq_refl (binding guestFn__decode_witness_node_mpt) <: FLOOKUP installed (strlit "_decode_witness_node_mpt")=binding guestFn__decode_witness_node_mpt). Qed.
Lemma code__decode_witness_node : FLOOKUP installed (strlit "_decode_witness_node")=binding guestFn__decode_witness_node.
Proof. exact (eq_refl (binding guestFn__decode_witness_node) <: FLOOKUP installed (strlit "_decode_witness_node")=binding guestFn__decode_witness_node). Qed.
Lemma code_decode_witness_to_mpt : FLOOKUP installed (strlit "decode_witness_to_mpt")=binding guestFn_decode_witness_to_mpt.
Proof. exact (eq_refl (binding guestFn_decode_witness_to_mpt) <: FLOOKUP installed (strlit "decode_witness_to_mpt")=binding guestFn_decode_witness_to_mpt). Qed.
Lemma code_state_init : FLOOKUP installed (strlit "state_init")=binding guestFn_state_init.
Proof. exact (eq_refl (binding guestFn_state_init) <: FLOOKUP installed (strlit "state_init")=binding guestFn_state_init). Qed.
Lemma code_mpt_fail : FLOOKUP installed (strlit "mpt_fail")=binding guestFn_mpt_fail.
Proof. exact (eq_refl (binding guestFn_mpt_fail) <: FLOOKUP installed (strlit "mpt_fail")=binding guestFn_mpt_fail). Qed.
Lemma code_htab_del : FLOOKUP installed (strlit "htab_del")=binding guestFn_htab_del.
Proof. exact (eq_refl (binding guestFn_htab_del) <: FLOOKUP installed (strlit "htab_del")=binding guestFn_htab_del). Qed.
Lemma code_tx_list_item : FLOOKUP installed (strlit "tx_list_item")=binding guestFn_tx_list_item.
Proof. exact (eq_refl (binding guestFn_tx_list_item) <: FLOOKUP installed (strlit "tx_list_item")=binding guestFn_tx_list_item). Qed.
Lemma code_rlp_decode_fully : FLOOKUP installed (strlit "rlp_decode_fully")=binding guestFn_rlp_decode_fully.
Proof. exact (eq_refl (binding guestFn_rlp_decode_fully) <: FLOOKUP installed (strlit "rlp_decode_fully")=binding guestFn_rlp_decode_fully). Qed.
Lemma code_rlp_bytes_to_word : FLOOKUP installed (strlit "rlp_bytes_to_word")=binding guestFn_rlp_bytes_to_word.
Proof. exact (eq_refl (binding guestFn_rlp_bytes_to_word) <: FLOOKUP installed (strlit "rlp_bytes_to_word")=binding guestFn_rlp_bytes_to_word). Qed.
Lemma code_rlp_encode_bytes : FLOOKUP installed (strlit "rlp_encode_bytes")=binding guestFn_rlp_encode_bytes.
Proof. exact (eq_refl (binding guestFn_rlp_encode_bytes) <: FLOOKUP installed (strlit "rlp_encode_bytes")=binding guestFn_rlp_encode_bytes). Qed.
Lemma code_rlp_write_header : FLOOKUP installed (strlit "rlp_write_header")=binding guestFn_rlp_write_header.
Proof. exact (eq_refl (binding guestFn_rlp_write_header) <: FLOOKUP installed (strlit "rlp_write_header")=binding guestFn_rlp_write_header). Qed.
Lemma code_rlp_be_len : FLOOKUP installed (strlit "rlp_be_len")=binding guestFn_rlp_be_len.
Proof. exact (eq_refl (binding guestFn_rlp_be_len) <: FLOOKUP installed (strlit "rlp_be_len")=binding guestFn_rlp_be_len). Qed.
