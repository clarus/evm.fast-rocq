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
From Candidate.Round Require Import Mapped Charge Progress Meter MeterCall Quiet Walks Rate PrimeCode PrimeScan Euclid Falls Halving InversionLoop SixShift SixChain SixOutcome.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition proof : {b:N | Meter.finite (routine guestFn_bls_fp_inv_raw) b}.
Proof.
 eexists. cbn [routine guestFn_bls_fp_inv_raw body].
 Rate.separate withPrime_ok.
 eapply (InversionLoop.full 384 (peek uName) (peek vName)).
 - apply (SixChain.steps uName x1 vName);discriminate.
 - apply (SixChain.steps vName x2 uName);discriminate.
 - intros;split;reflexivity.
 - apply InversionLoop.simple;InversionLoop.trivial_prefix.
 - Falls.derive.
 - apply InversionLoop.simple;InversionLoop.trivial_prefix.
 - Falls.derive.
 - exact SixOutcome.subtract.
 - Falls.derive.
 - Rate.separate withPrime_ok.
   + eapply Halving.budget;[apply (SixChain.steps uName x1 vName);discriminate|Rate.derive withPrime_ok].
   + eapply Halving.budget;[apply (SixChain.steps vName x2 uName);discriminate|Rate.derive withPrime_ok].
Defined.
Definition fee := Eval vm_compute in proj1_sig proof.
Theorem cost : child blank (strlit "bls_fp_inv_raw") fee.
Proof.
 eapply Meter.assign;[exact code_bls_fp_inv_raw|].
 assert (B:proj1_sig proof=fee) by (vm_cast_no_check (eq_refl fee)).
 rewrite <- B;exact (proj2_sig proof).
Qed.
Eval vm_compute in fee.
