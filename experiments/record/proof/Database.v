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
From Candidate.Round Require Import Mapped Charge Progress Affine Access IndexCode Meter Quiet Rate Walks Doubled HashScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Definition calculation : {b:N | Meter.finite (routine guestFn_nodedb_build) b}.
Proof.
 eexists. cbn [routine guestFn_nodedb_build body]. apply Quiet.dec. eapply Quiet.seq.
 - exact Doubled.cost.
 - Rate.use_entry hashed_ok. apply Quiet.dec. eapply Quiet.seq;[|Rate.derive hashed_ok]. eapply (Walks.array _ _ _ _ 16).
   + unfold hi;lia.
   + apply Access.prefix,call_read,word_read.
   + reflexivity.
   + reflexivity.
   + Rate.derive hashed_ok.
Defined.
Definition fee := Eval vm_compute in proj1_sig calculation.
Theorem cost : child blank (strlit "nodedb_build") fee.
Proof.
 eapply Meter.assign;[exact code_nodedb_build|].
 assert (B:proj1_sig calculation=fee) by (vm_cast_no_check (eq_refl fee)).
 rewrite <- B;exact (proj2_sig calculation).
Qed.
Definition indexed := freshPrice hashed (strlit "nodedb_build") fee.
Lemma indexed_ok : free indexed.
Proof. exact (Meter.insert _ _ _ _ hashed_ok cost). Qed.
Eval vm_compute in fee.
