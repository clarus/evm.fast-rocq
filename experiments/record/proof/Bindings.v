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
Lemma code_sha256_pair : FLOOKUP installed (strlit "sha256_pair")=binding guestFn_sha256_pair.
Proof. exact (eq_refl (binding guestFn_sha256_pair) <: FLOOKUP installed (strlit "sha256_pair")=binding guestFn_sha256_pair). Qed.
Lemma code_merkleize : FLOOKUP installed (strlit "merkleize")=binding guestFn_merkleize.
Proof. exact (eq_refl (binding guestFn_merkleize) <: FLOOKUP installed (strlit "merkleize")=binding guestFn_merkleize). Qed.
Lemma code_merkleize_progressive : FLOOKUP installed (strlit "merkleize_progressive")=binding guestFn_merkleize_progressive.
Proof. exact (eq_refl (binding guestFn_merkleize_progressive) <: FLOOKUP installed (strlit "merkleize_progressive")=binding guestFn_merkleize_progressive). Qed.
Lemma code_htr_pcontainer : FLOOKUP installed (strlit "htr_pcontainer")=binding guestFn_htr_pcontainer.
Proof. exact (eq_refl (binding guestFn_htr_pcontainer) <: FLOOKUP installed (strlit "htr_pcontainer")=binding guestFn_htr_pcontainer). Qed.
Lemma code_htr_payload : FLOOKUP installed (strlit "htr_payload")=binding guestFn_htr_payload.
Proof. exact (eq_refl (binding guestFn_htr_payload) <: FLOOKUP installed (strlit "htr_payload")=binding guestFn_htr_payload). Qed.
Lemma code_htr_request_list : FLOOKUP installed (strlit "htr_request_list")=binding guestFn_htr_request_list.
Proof. exact (eq_refl (binding guestFn_htr_request_list) <: FLOOKUP installed (strlit "htr_request_list")=binding guestFn_htr_request_list). Qed.
Lemma code_htr_requests : FLOOKUP installed (strlit "htr_requests")=binding guestFn_htr_requests.
Proof. exact (eq_refl (binding guestFn_htr_requests) <: FLOOKUP installed (strlit "htr_requests")=binding guestFn_htr_requests). Qed.
Lemma code_htr_new_payload_request : FLOOKUP installed (strlit "htr_new_payload_request")=binding guestFn_htr_new_payload_request.
Proof. exact (eq_refl (binding guestFn_htr_new_payload_request) <: FLOOKUP installed (strlit "htr_new_payload_request")=binding guestFn_htr_new_payload_request). Qed.
Lemma code_htr_withdrawal : FLOOKUP installed (strlit "htr_withdrawal")=binding guestFn_htr_withdrawal.
Proof. exact (eq_refl (binding guestFn_htr_withdrawal) <: FLOOKUP installed (strlit "htr_withdrawal")=binding guestFn_htr_withdrawal). Qed.
Lemma code_htr_deposit : FLOOKUP installed (strlit "htr_deposit")=binding guestFn_htr_deposit.
Proof. exact (eq_refl (binding guestFn_htr_deposit) <: FLOOKUP installed (strlit "htr_deposit")=binding guestFn_htr_deposit). Qed.
Lemma code_htr_wdreq : FLOOKUP installed (strlit "htr_wdreq")=binding guestFn_htr_wdreq.
Proof. exact (eq_refl (binding guestFn_htr_wdreq) <: FLOOKUP installed (strlit "htr_wdreq")=binding guestFn_htr_wdreq). Qed.
Lemma code_htr_cons : FLOOKUP installed (strlit "htr_cons")=binding guestFn_htr_cons.
Proof. exact (eq_refl (binding guestFn_htr_cons) <: FLOOKUP installed (strlit "htr_cons")=binding guestFn_htr_cons). Qed.
Lemma code_htr_bdep : FLOOKUP installed (strlit "htr_bdep")=binding guestFn_htr_bdep.
Proof. exact (eq_refl (binding guestFn_htr_bdep) <: FLOOKUP installed (strlit "htr_bdep")=binding guestFn_htr_bdep). Qed.
Lemma code_htr_bexit : FLOOKUP installed (strlit "htr_bexit")=binding guestFn_htr_bexit.
Proof. exact (eq_refl (binding guestFn_htr_bexit) <: FLOOKUP installed (strlit "htr_bexit")=binding guestFn_htr_bexit). Qed.
Lemma code_verify_stateless_new_payload : FLOOKUP installed (strlit "verify_stateless_new_payload")=binding guestFn_verify_stateless_new_payload.
Proof. exact (eq_refl (binding guestFn_verify_stateless_new_payload) <: FLOOKUP installed (strlit "verify_stateless_new_payload")=binding guestFn_verify_stateless_new_payload). Qed.
Lemma code_run_attempt : FLOOKUP installed (strlit "run_attempt")=binding guestFn_run_attempt.
Proof. exact (eq_refl (binding guestFn_run_attempt) <: FLOOKUP installed (strlit "run_attempt")=binding guestFn_run_attempt). Qed.
Lemma code_execute_block : FLOOKUP installed (strlit "execute_block")=binding guestFn_execute_block.
Proof. exact (eq_refl (binding guestFn_execute_block) <: FLOOKUP installed (strlit "execute_block")=binding guestFn_execute_block). Qed.
Lemma code_run_frames : FLOOKUP installed (strlit "run_frames")=binding guestFn_run_frames.
Proof. exact (eq_refl (binding guestFn_run_frames) <: FLOOKUP installed (strlit "run_frames")=binding guestFn_run_frames). Qed.
