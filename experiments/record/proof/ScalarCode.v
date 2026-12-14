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
Lemma code_tx_scalar_u256 : FLOOKUP installed (strlit "tx_scalar_u256")=binding guestFn_tx_scalar_u256.
Proof. exact (eq_refl (binding guestFn_tx_scalar_u256) <: FLOOKUP installed (strlit "tx_scalar_u256")=binding guestFn_tx_scalar_u256). Qed.
Lemma code_tx_scalar_item : FLOOKUP installed (strlit "tx_scalar_item")=binding guestFn_tx_scalar_item.
Proof. exact (eq_refl (binding guestFn_tx_scalar_item) <: FLOOKUP installed (strlit "tx_scalar_item")=binding guestFn_tx_scalar_item). Qed.
Lemma code_tx_is_blob : FLOOKUP installed (strlit "tx_is_blob")=binding guestFn_tx_is_blob.
Proof. exact (eq_refl (binding guestFn_tx_is_blob) <: FLOOKUP installed (strlit "tx_is_blob")=binding guestFn_tx_is_blob). Qed.
Lemma code_tx_to_item : FLOOKUP installed (strlit "tx_to_item")=binding guestFn_tx_to_item.
Proof. exact (eq_refl (binding guestFn_tx_to_item) <: FLOOKUP installed (strlit "tx_to_item")=binding guestFn_tx_to_item). Qed.
Lemma code_tx_bytes_item : FLOOKUP installed (strlit "tx_bytes_item")=binding guestFn_tx_bytes_item.
Proof. exact (eq_refl (binding guestFn_tx_bytes_item) <: FLOOKUP installed (strlit "tx_bytes_item")=binding guestFn_tx_bytes_item). Qed.
