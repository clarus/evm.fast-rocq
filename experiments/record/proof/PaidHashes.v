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
From Candidate.Round Require Import Mapped Charge Progress Access Meter Quiet Rate Walks CheckCode Database U256 Taylor.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Definition request_run : {b:N | Meter.finite (routine guestFn_compute_requests_hash) b}.
Proof.
 eexists. cbn [routine guestFn_compute_requests_hash body].
 do 2 (Rate.use_entry indexed_ok). apply Quiet.dec. eapply Quiet.seq;[|Rate.derive indexed_ok].
 eapply (Walks.array _ _ _ _ 16).
 - unfold hi;lia.
 - apply Access.prefix,call_read,word_read.
 - reflexivity.
 - reflexivity.
 - Rate.derive indexed_ok.
Defined.
Definition fee := Eval vm_compute in proj1_sig request_run.
Theorem cost : child blank (strlit "compute_requests_hash") fee.
Proof.
 eapply Meter.assign;[exact code_compute_requests_hash|].
 assert (B:proj1_sig request_run=fee) by (vm_cast_no_check (eq_refl fee)).
 rewrite <- B;exact (proj2_sig request_run).
Qed.
Definition requests := freshPrice indexed (strlit "compute_requests_hash") fee.
Lemma requests_ok : free requests.
Proof. exact (Meter.insert _ _ _ _ indexed_ok cost). Qed.
Definition maths := freshPrice (freshPrice (freshPrice requests
 (strlit "u256_divmod") U256.rate) (strlit "u256_div") U256.price) Taylor.name Taylor.fee.
Lemma maths_ok : free maths.
Proof.
 unfold maths. apply Meter.insert;[|apply include;exact Taylor.cost].
 apply Meter.insert;[|apply include;exact U256.division].
 apply Meter.insert;[exact requests_ok|apply include;exact U256.divmod].
Qed.
Eval vm_compute in fee.
