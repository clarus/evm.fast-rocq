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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit .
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

Ltac pass_prefix :=
 repeat lazymatch goal with
 | |- scan _ (Dec _ _ (panLang.Const _) (Seq (While _ _) _)) _=>
    let v:=fresh "v" in let H:=fresh "E" in
    intros v H _;injection H as H;subst v;apply choose_left;[|vm_compute;reflexivity];
    eapply down;[vm_compute;reflexivity|vm_compute;reflexivity|apply CountVisit.single|apply WordData.local|vm_compute;congruence]
 | |- scan _ (Seq _ _) _=>split;[apply quiet;vm_compute;reflexivity|intros ? _]
 | |- scan _ (Dec _ _ _ _) _=>intros ? _ _
 | |- scan _ (DecCall _ _ _ _ _) _=>intros ? ? ? _ _
 end.
Theorem fp12_pow_absx : times (at_fn guestFn_fp12_pow_absx 0) 64.
Proof.
 cbn [at_fn loops routine guestFn_fp12_pow_absx panLang.body List.nth List.app].
 apply (paid (routine guestFn_fp12_pow_absx));[vm_compute;reflexivity|].
 intros s L. cbn [routine guestFn_fp12_pow_absx panLang.body].
 pass_prefix.
Qed.
Theorem pair_miller_loop : times (at_fn guestFn_pair_miller_loop 0) 63.
Proof.
 cbn [at_fn loops routine guestFn_pair_miller_loop panLang.body List.nth List.app].
 apply (paid (routine guestFn_pair_miller_loop));[vm_compute;reflexivity|].
 intros s L. cbn [routine guestFn_pair_miller_loop panLang.body].
 pass_prefix.
Qed.
Theorem bn254_miller_raw : times (at_fn guestFn_bn254_miller_raw 0) 64.
Proof.
 cbn [at_fn loops routine guestFn_bn254_miller_raw panLang.body List.nth List.app].
 apply (paid (routine guestFn_bn254_miller_raw));[vm_compute;reflexivity|].
 intros s L. cbn [routine guestFn_bn254_miller_raw panLang.body].
 pass_prefix.
Qed.
