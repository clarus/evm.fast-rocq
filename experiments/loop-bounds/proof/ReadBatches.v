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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit FrameFields CellVars Quartet LoopCases ZeroScan ReadRow Terminal PolyCode ReadZero ReadBLS ReadBN.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
Implicit Types (e:exp 64) (xs:list instance) (fuel:nat).
Import Lexical.
Import LexicalScan.
Import asm panLang.
Implicit Types (i j k n:N).
Import CountVisit.
Import Completion WordData.
Implicit Types (x y:exp 64) (d:N) (f:funname).
Import ReadRow.
Import ReadZero.
Import ReadBLS.
Theorem bls_g1_msm_exec : times (at_fn guestFn_bls_g1_msm_exec 0) (slots 160).
Proof.
 cbn [at_fn loops routine guestFn_bls_g1_msm_exec panLang.body List.nth List.app].
 eapply (DispatchCount.stride _ _ (row (strlit "data") 160) 160).
 - unfold hi;lia.
 - apply ReadBLS.uses,g1_decode.
 - apply ReadRow.progress;vm_compute;reflexivity.
Qed.
Theorem bls_g2_msm_exec : times (at_fn guestFn_bls_g2_msm_exec 0) (slots 288).
Proof.
 cbn [at_fn loops routine guestFn_bls_g2_msm_exec panLang.body List.nth List.app].
 eapply (DispatchCount.stride _ _ (row (strlit "data") 288) 288).
 - unfold hi;lia.
 - apply ReadBLS.uses,g2_decode.
 - apply ReadRow.progress;vm_compute;reflexivity.
Qed.
Theorem bls_pairing_exec : times (at_fn guestFn_bls_pairing_exec 0) (slots 384).
Proof.
 cbn [at_fn loops routine guestFn_bls_pairing_exec panLang.body List.nth List.app].
 eapply (DispatchCount.stride _ _ (row (strlit "data") 384) 384).
 - unfold hi;lia.
 - apply ReadBLS.uses,g1_decode.
 - apply ReadRow.progress;vm_compute;reflexivity.
Qed.
Theorem bn254_pairing_check : times (at_fn guestFn_bn254_pairing_check 0) (slots 192).
Proof.
 cbn [at_fn loops routine guestFn_bn254_pairing_check panLang.body List.nth List.app].
 eapply (DispatchCount.stride _ _ (row (strlit "pairs") 192) 192).
 - unfold hi;lia.
 - apply ReadBLS.uses,bn254_parse_g1.
 - apply ReadRow.progress;vm_compute;reflexivity.
Qed.
