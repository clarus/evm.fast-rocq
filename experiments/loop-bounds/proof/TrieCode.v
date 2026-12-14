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
Lemma code_mpt_fail : FLOOKUP installed (strlit "mpt_fail")=binding guestFn_mpt_fail.
Proof. exact (eq_refl (binding guestFn_mpt_fail) <: FLOOKUP installed (strlit "mpt_fail")=binding guestFn_mpt_fail). Qed.
Lemma code_min : FLOOKUP installed (strlit "min")=binding guestFn_min.
Proof. exact (eq_refl (binding guestFn_min) <: FLOOKUP installed (strlit "min")=binding guestFn_min). Qed.
Lemma code_common_prefix_length : FLOOKUP installed (strlit "common_prefix_length")=binding guestFn_common_prefix_length.
Proof. exact (eq_refl (binding guestFn_common_prefix_length) <: FLOOKUP installed (strlit "common_prefix_length")=binding guestFn_common_prefix_length). Qed.
Lemma code_node_invalidate : FLOOKUP installed (strlit "node_invalidate")=binding guestFn_node_invalidate.
Proof. exact (eq_refl (binding guestFn_node_invalidate) <: FLOOKUP installed (strlit "node_invalidate")=binding guestFn_node_invalidate). Qed.
Lemma code__collapse_branch : FLOOKUP installed (strlit "_collapse_branch")=binding guestFn__collapse_branch.
Proof. exact (eq_refl (binding guestFn__collapse_branch) <: FLOOKUP installed (strlit "_collapse_branch")=binding guestFn__collapse_branch). Qed.
Lemma code__delete_ext_finish : FLOOKUP installed (strlit "_delete_ext_finish")=binding guestFn__delete_ext_finish.
Proof. exact (eq_refl (binding guestFn__delete_ext_finish) <: FLOOKUP installed (strlit "_delete_ext_finish")=binding guestFn__delete_ext_finish). Qed.
Lemma code__node_needs_rlp : FLOOKUP installed (strlit "_node_needs_rlp")=binding guestFn__node_needs_rlp.
Proof. exact (eq_refl (binding guestFn__node_needs_rlp) <: FLOOKUP installed (strlit "_node_needs_rlp")=binding guestFn__node_needs_rlp). Qed.
Lemma code__node_rlp_begin : FLOOKUP installed (strlit "_node_rlp_begin")=binding guestFn__node_rlp_begin.
Proof. exact (eq_refl (binding guestFn__node_rlp_begin) <: FLOOKUP installed (strlit "_node_rlp_begin")=binding guestFn__node_rlp_begin). Qed.
Lemma code__node_rlp_finish : FLOOKUP installed (strlit "_node_rlp_finish")=binding guestFn__node_rlp_finish.
Proof. exact (eq_refl (binding guestFn__node_rlp_finish) <: FLOOKUP installed (strlit "_node_rlp_finish")=binding guestFn__node_rlp_finish). Qed.
Lemma code_scratch_mark : FLOOKUP installed (strlit "scratch_mark")=binding guestFn_scratch_mark.
Proof. exact (eq_refl (binding guestFn_scratch_mark) <: FLOOKUP installed (strlit "scratch_mark")=binding guestFn_scratch_mark). Qed.
Lemma code_node_new_ext : FLOOKUP installed (strlit "node_new_ext")=binding guestFn_node_new_ext.
Proof. exact (eq_refl (binding guestFn_node_new_ext) <: FLOOKUP installed (strlit "node_new_ext")=binding guestFn_node_new_ext). Qed.
Lemma code_node_new_branch : FLOOKUP installed (strlit "node_new_branch")=binding guestFn_node_new_branch.
Proof. exact (eq_refl (binding guestFn_node_new_branch) <: FLOOKUP installed (strlit "node_new_branch")=binding guestFn_node_new_branch). Qed.
Lemma code_node_new_leaf : FLOOKUP installed (strlit "node_new_leaf")=binding guestFn_node_new_leaf.
Proof. exact (eq_refl (binding guestFn_node_new_leaf) <: FLOOKUP installed (strlit "node_new_leaf")=binding guestFn_node_new_leaf). Qed.
Lemma code_node_new_hashed : FLOOKUP installed (strlit "node_new_hashed")=binding guestFn_node_new_hashed.
Proof. exact (eq_refl (binding guestFn_node_new_hashed) <: FLOOKUP installed (strlit "node_new_hashed")=binding guestFn_node_new_hashed). Qed.
Lemma code_rlp_item : FLOOKUP installed (strlit "rlp_item")=binding guestFn_rlp_item.
Proof. exact (eq_refl (binding guestFn_rlp_item) <: FLOOKUP installed (strlit "rlp_item")=binding guestFn_rlp_item). Qed.
Lemma code_rlp_list_to_slices : FLOOKUP installed (strlit "rlp_list_to_slices")=binding guestFn_rlp_list_to_slices.
Proof. exact (eq_refl (binding guestFn_rlp_list_to_slices) <: FLOOKUP installed (strlit "rlp_list_to_slices")=binding guestFn_rlp_list_to_slices). Qed.
Lemma code_rlp_decode_fully : FLOOKUP installed (strlit "rlp_decode_fully")=binding guestFn_rlp_decode_fully.
Proof. exact (eq_refl (binding guestFn_rlp_decode_fully) <: FLOOKUP installed (strlit "rlp_decode_fully")=binding guestFn_rlp_decode_fully). Qed.
Lemma code_nodedb_lookup : FLOOKUP installed (strlit "nodedb_lookup")=binding guestFn_nodedb_lookup.
Proof. exact (eq_refl (binding guestFn_nodedb_lookup) <: FLOOKUP installed (strlit "nodedb_lookup")=binding guestFn_nodedb_lookup). Qed.
Lemma code_compact_to_nibbles : FLOOKUP installed (strlit "compact_to_nibbles")=binding guestFn_compact_to_nibbles.
Proof. exact (eq_refl (binding guestFn_compact_to_nibbles) <: FLOOKUP installed (strlit "compact_to_nibbles")=binding guestFn_compact_to_nibbles). Qed.
