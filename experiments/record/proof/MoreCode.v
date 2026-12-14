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
Lemma code_scratch_mark : FLOOKUP installed (strlit "scratch_mark")=binding guestFn_scratch_mark.
Proof. exact (eq_refl (binding guestFn_scratch_mark) <: FLOOKUP installed (strlit "scratch_mark")=binding guestFn_scratch_mark). Qed.
Lemma code_scratch_release : FLOOKUP installed (strlit "scratch_release")=binding guestFn_scratch_release.
Proof. exact (eq_refl (binding guestFn_scratch_release) <: FLOOKUP installed (strlit "scratch_release")=binding guestFn_scratch_release). Qed.
Lemma code_rlp_item : FLOOKUP installed (strlit "rlp_item")=binding guestFn_rlp_item.
Proof. exact (eq_refl (binding guestFn_rlp_item) <: FLOOKUP installed (strlit "rlp_item")=binding guestFn_rlp_item). Qed.
Lemma code_rlp_list_to_slices : FLOOKUP installed (strlit "rlp_list_to_slices")=binding guestFn_rlp_list_to_slices.
Proof. exact (eq_refl (binding guestFn_rlp_list_to_slices) <: FLOOKUP installed (strlit "rlp_list_to_slices")=binding guestFn_rlp_list_to_slices). Qed.
Lemma code_rlp_item_total_unchecked : FLOOKUP installed (strlit "rlp_item_total_unchecked")=binding guestFn_rlp_item_total_unchecked.
Proof. exact (eq_refl (binding guestFn_rlp_item_total_unchecked) <: FLOOKUP installed (strlit "rlp_item_total_unchecked")=binding guestFn_rlp_item_total_unchecked). Qed.
Lemma code_htab_find_leaf : FLOOKUP installed (strlit "htab_find_leaf")=binding guestFn_htab_find_leaf.
Proof. exact (eq_refl (binding guestFn_htab_find_leaf) <: FLOOKUP installed (strlit "htab_find_leaf")=binding guestFn_htab_find_leaf). Qed.
Lemma code_htab_truncate : FLOOKUP installed (strlit "htab_truncate")=binding guestFn_htab_truncate.
Proof. exact (eq_refl (binding guestFn_htab_truncate) <: FLOOKUP installed (strlit "htab_truncate")=binding guestFn_htab_truncate). Qed.
Lemma code_htab_set : FLOOKUP installed (strlit "htab_set")=binding guestFn_htab_set.
Proof. exact (eq_refl (binding guestFn_htab_set) <: FLOOKUP installed (strlit "htab_set")=binding guestFn_htab_set). Qed.
Lemma code_trie_walk : FLOOKUP installed (strlit "trie_walk")=binding guestFn_trie_walk.
Proof. exact (eq_refl (binding guestFn_trie_walk) <: FLOOKUP installed (strlit "trie_walk")=binding guestFn_trie_walk). Qed.
Lemma code__mpt_insert_node : FLOOKUP installed (strlit "_mpt_insert_node")=binding guestFn__mpt_insert_node.
Proof. exact (eq_refl (binding guestFn__mpt_insert_node) <: FLOOKUP installed (strlit "_mpt_insert_node")=binding guestFn__mpt_insert_node). Qed.
Lemma code__mpt_delete_node_body : FLOOKUP installed (strlit "_mpt_delete_node_body")=binding guestFn__mpt_delete_node_body.
Proof. exact (eq_refl (binding guestFn__mpt_delete_node_body) <: FLOOKUP installed (strlit "_mpt_delete_node_body")=binding guestFn__mpt_delete_node_body). Qed.
Lemma code__node_rlp_fill : FLOOKUP installed (strlit "_node_rlp_fill")=binding guestFn__node_rlp_fill.
Proof. exact (eq_refl (binding guestFn__node_rlp_fill) <: FLOOKUP installed (strlit "_node_rlp_fill")=binding guestFn__node_rlp_fill). Qed.
Lemma code_bn_divmnu : FLOOKUP installed (strlit "bn_divmnu")=binding guestFn_bn_divmnu.
Proof. exact (eq_refl (binding guestFn_bn_divmnu) <: FLOOKUP installed (strlit "bn_divmnu")=binding guestFn_bn_divmnu). Qed.
Lemma code_divmnu : FLOOKUP installed (strlit "divmnu")=binding guestFn_divmnu.
Proof. exact (eq_refl (binding guestFn_divmnu) <: FLOOKUP installed (strlit "divmnu")=binding guestFn_divmnu). Qed.
Lemma code_add_to_bloom : FLOOKUP installed (strlit "add_to_bloom")=binding guestFn_add_to_bloom.
Proof. exact (eq_refl (binding guestFn_add_to_bloom) <: FLOOKUP installed (strlit "add_to_bloom")=binding guestFn_add_to_bloom). Qed.
Lemma code_encode_account : FLOOKUP installed (strlit "encode_account")=binding guestFn_encode_account.
Proof. exact (eq_refl (binding guestFn_encode_account) <: FLOOKUP installed (strlit "encode_account")=binding guestFn_encode_account). Qed.
Lemma code_fq_poly_submul : FLOOKUP installed (strlit "fq_poly_submul")=binding guestFn_fq_poly_submul.
Proof. exact (eq_refl (binding guestFn_fq_poly_submul) <: FLOOKUP installed (strlit "fq_poly_submul")=binding guestFn_fq_poly_submul). Qed.
Lemma code_fq12_mul : FLOOKUP installed (strlit "fq12_mul")=binding guestFn_fq12_mul.
Proof. exact (eq_refl (binding guestFn_fq12_mul) <: FLOOKUP installed (strlit "fq12_mul")=binding guestFn_fq12_mul). Qed.
Lemma code_state_restore : FLOOKUP installed (strlit "state_restore")=binding guestFn_state_restore.
Proof. exact (eq_refl (binding guestFn_state_restore) <: FLOOKUP installed (strlit "state_restore")=binding guestFn_state_restore). Qed.
Lemma code_sort_elems : FLOOKUP installed (strlit "sort_elems")=binding guestFn_sort_elems.
Proof. exact (eq_refl (binding guestFn_sort_elems) <: FLOOKUP installed (strlit "sort_elems")=binding guestFn_sort_elems). Qed.
Lemma code__decode_witness_node_body : FLOOKUP installed (strlit "_decode_witness_node_body")=binding guestFn__decode_witness_node_body.
Proof. exact (eq_refl (binding guestFn__decode_witness_node_body) <: FLOOKUP installed (strlit "_decode_witness_node_body")=binding guestFn__decode_witness_node_body). Qed.
Lemma code_modinv_bin : FLOOKUP installed (strlit "modinv_bin")=binding guestFn_modinv_bin.
Proof. exact (eq_refl (binding guestFn_modinv_bin) <: FLOOKUP installed (strlit "modinv_bin")=binding guestFn_modinv_bin). Qed.
Lemma code_bls_fp_inv_raw : FLOOKUP installed (strlit "bls_fp_inv_raw")=binding guestFn_bls_fp_inv_raw.
Proof. exact (eq_refl (binding guestFn_bls_fp_inv_raw) <: FLOOKUP installed (strlit "bls_fp_inv_raw")=binding guestFn_bls_fp_inv_raw). Qed.
Lemma code_run_frames : FLOOKUP installed (strlit "run_frames")=binding guestFn_run_frames.
Proof. exact (eq_refl (binding guestFn_run_frames) <: FLOOKUP installed (strlit "run_frames")=binding guestFn_run_frames). Qed.
Lemma code_p256_fp_mul : FLOOKUP installed (strlit "p256_fp_mul")=binding guestFn_p256_fp_mul.
Proof. exact (eq_refl (binding guestFn_p256_fp_mul) <: FLOOKUP installed (strlit "p256_fp_mul")=binding guestFn_p256_fp_mul). Qed.
Lemma code_p256_fp_sqr : FLOOKUP installed (strlit "p256_fp_sqr")=binding guestFn_p256_fp_sqr.
Proof. exact (eq_refl (binding guestFn_p256_fp_sqr) <: FLOOKUP installed (strlit "p256_fp_sqr")=binding guestFn_p256_fp_sqr). Qed.
Lemma code_taylor_exponential : FLOOKUP installed (strlit "taylor_exponential")=binding guestFn_taylor_exponential.
Proof. exact (eq_refl (binding guestFn_taylor_exponential) <: FLOOKUP installed (strlit "taylor_exponential")=binding guestFn_taylor_exponential). Qed.
Lemma code_fq12_inv : FLOOKUP installed (strlit "fq12_inv")=binding guestFn_fq12_inv.
Proof. exact (eq_refl (binding guestFn_fq12_inv) <: FLOOKUP installed (strlit "fq12_inv")=binding guestFn_fq12_inv). Qed.
