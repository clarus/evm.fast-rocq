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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Triple Static SliceScan Bindings Meter MeterCall Quiet Invoice Attach Attempt Catalogue RecordBoard.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling.

Local Opaque recordBook.
Definition outer := route recordBook.
Lemma outer_ok : valid outer recordBookFees.
Proof. exact recordBookValid. Qed.
Definition computed : {b:N | cost outer (routine guestFn_run_attempt) b}.
Proof. eexists. cbn [routine guestFn_run_attempt body]. Attempt.path_price outer_ok. Defined.
Definition ticks := Eval vm_compute in proj1_sig computed.
Theorem run : cost outer (routine guestFn_run_attempt) ticks.
Proof.
 assert (B:proj1_sig computed=ticks) by (vm_cast_no_check (eq_refl ticks)).
 rewrite <- B. exact (proj2_sig computed).
Qed.

Eval vm_compute in ticks.
