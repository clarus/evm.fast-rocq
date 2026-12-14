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
From Candidate.Round Require Import Mapped Charge Progress Meter MeterCall Quiet Rate ReadOnly Mobile Twin HeapCode MoreCode AuditCode MergeScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Lemma compares : ReadOnly.pure (strlit "memeq").
Proof.
 eapply ReadOnly.bind;[exact code_memeq|]. cbn [routine guestFn_memeq body].
 ReadOnly.inspect ltac:(fail).
Qed.
Lemma rejects : ReadOnly.pure (strlit "mpt_fail").
Proof.
 eapply ReadOnly.bind;[exact code_mpt_fail|]. cbn [routine guestFn_mpt_fail body].
 ReadOnly.inspect ltac:(fail).
Qed.
Definition proof : {b:N | Meter.finite (routine guestFn_trie_walk) b}.
Proof.
 eexists. cbn [routine guestFn_trie_walk body].
 Rate.separate merged_ok.
 eapply (Twin.cost (strlit "node") (strlit "pos")).
 - ReadOnly.inspect ltac:(first [exact compares|exact rejects]).
 - Mobile.solve_moves.
 - Rate.derive merged_ok.
Defined.
Definition fee := Eval vm_compute in proj1_sig proof.
Theorem cost : child blank (strlit "trie_walk") fee.
Proof.
 eapply Meter.assign;[exact code_trie_walk|].
 assert (B:proj1_sig proof=fee) by (vm_cast_no_check (eq_refl fee)).
 rewrite <- B;exact (proj2_sig proof).
Qed.
Eval vm_compute in fee.
