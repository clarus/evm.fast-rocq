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
Lemma code_memeq : FLOOKUP installed (strlit "memeq")=binding guestFn_memeq.
Proof. exact (eq_refl (binding guestFn_memeq) <: FLOOKUP installed (strlit "memeq")=binding guestFn_memeq). Qed.
Lemma code_htab_find_leaf : FLOOKUP installed (strlit "htab_find_leaf")=binding guestFn_htab_find_leaf.
Proof. exact (eq_refl (binding guestFn_htab_find_leaf) <: FLOOKUP installed (strlit "htab_find_leaf")=binding guestFn_htab_find_leaf). Qed.
Lemma code_htab_del : FLOOKUP installed (strlit "htab_del")=binding guestFn_htab_del.
Proof. exact (eq_refl (binding guestFn_htab_del) <: FLOOKUP installed (strlit "htab_del")=binding guestFn_htab_del). Qed.
Lemma code_htab_truncate : FLOOKUP installed (strlit "htab_truncate")=binding guestFn_htab_truncate.
Proof. exact (eq_refl (binding guestFn_htab_truncate) <: FLOOKUP installed (strlit "htab_truncate")=binding guestFn_htab_truncate). Qed.
Lemma code_htab_new : FLOOKUP installed (strlit "htab_new")=binding guestFn_htab_new.
Proof. exact (eq_refl (binding guestFn_htab_new) <: FLOOKUP installed (strlit "htab_new")=binding guestFn_htab_new). Qed.
Lemma code_htab_set : FLOOKUP installed (strlit "htab_set")=binding guestFn_htab_set.
Proof. exact (eq_refl (binding guestFn_htab_set) <: FLOOKUP installed (strlit "htab_set")=binding guestFn_htab_set). Qed.
Lemma code__mpt_delete_node_body : FLOOKUP installed (strlit "_mpt_delete_node_body")=binding guestFn__mpt_delete_node_body.
Proof. exact (eq_refl (binding guestFn__mpt_delete_node_body) <: FLOOKUP installed (strlit "_mpt_delete_node_body")=binding guestFn__mpt_delete_node_body). Qed.
Lemma code__node_rlp_fill : FLOOKUP installed (strlit "_node_rlp_fill")=binding guestFn__node_rlp_fill.
Proof. exact (eq_refl (binding guestFn__node_rlp_fill) <: FLOOKUP installed (strlit "_node_rlp_fill")=binding guestFn__node_rlp_fill). Qed.
Lemma code__decode_witness_node_body : FLOOKUP installed (strlit "_decode_witness_node_body")=binding guestFn__decode_witness_node_body.
Proof. exact (eq_refl (binding guestFn__decode_witness_node_body) <: FLOOKUP installed (strlit "_decode_witness_node_body")=binding guestFn__decode_witness_node_body). Qed.
Lemma code__resolve_step : FLOOKUP installed (strlit "_resolve_step")=binding guestFn__resolve_step.
Proof. exact (eq_refl (binding guestFn__resolve_step) <: FLOOKUP installed (strlit "_resolve_step")=binding guestFn__resolve_step). Qed.
Lemma code__decode_step : FLOOKUP installed (strlit "_decode_step")=binding guestFn__decode_step.
Proof. exact (eq_refl (binding guestFn__decode_step) <: FLOOKUP installed (strlit "_decode_step")=binding guestFn__decode_step). Qed.
