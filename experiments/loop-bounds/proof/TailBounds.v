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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances Cyclic .
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit CallProof SiteCheck SiteScan CellVars ScalarArgs FrameFields BitCount Length256 CountBits LoopCases PaintCode TailLimit TailTurns .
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
Implicit Types (id f:funname) (C:funname->list (exp 64)->bool).
Import SiteScan.
Import ScalarArgs.

Import WordData.
Import PaintCode.
Implicit Types (d:N).
Import TailLimit.
Import TailTurns.

Ltac pass_left :=
 split;[apply Lexical.quiet;vm_compute;reflexivity|intros ? _].
Ltac pass32:=
 let Y:=fresh "Y" in let u:=fresh "u" in
 split;[apply Lexical.quiet;vm_compute;reflexivity|intros u Y];
 apply after32;[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|apply CountVisit.single|];
 eapply (TailLimit.done 32 32);[|exact Y];vm_compute;reflexivity.
Ltac pass8:=
 let Y:=fresh "Y" in let u:=fresh "u" in
 split;[apply Lexical.quiet;vm_compute;reflexivity|intros u Y];
 apply choose_left;[|vm_compute;reflexivity];
 apply after8;[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|apply CountVisit.single|];
 eapply (TailLimit.done 8 8);[|exact Y];vm_compute;reflexivity.
Theorem memcpy_3 :times (at_fn guestFn_memcpy 1) 3.
Proof.
 cbn [at_fn loops routine guestFn_memcpy panLang.body List.nth List.app].
 apply (CountVisit.paid (routine guestFn_memcpy));[vm_compute;reflexivity|].
 intros s L. cbn [routine guestFn_memcpy panLang.body].
 intros v _ _.
 apply choose_left;[|vm_compute;reflexivity]. split;[|exact Logic.I]. pass32.
Qed.
Theorem memcpy_7 :times (at_fn guestFn_memcpy 3) 7.
Proof.
 cbn [at_fn loops routine guestFn_memcpy panLang.body List.nth List.app].
 apply (CountVisit.paid (routine guestFn_memcpy));[vm_compute;reflexivity|].
 intros s L. cbn [routine guestFn_memcpy panLang.body].
 intros v _ _.
 pass_left. pass8.
Qed.
Theorem memzero_3 :times (at_fn guestFn_memzero 1) 3.
Proof.
 cbn [at_fn loops routine guestFn_memzero panLang.body List.nth List.app].
 apply (CountVisit.paid (routine guestFn_memzero));[vm_compute;reflexivity|].
 intros s L. cbn [routine guestFn_memzero panLang.body].
 intros v _ _.
 apply choose_left;[|vm_compute;reflexivity]. split;[|exact Logic.I]. pass32.
Qed.
Theorem memzero_7 :times (at_fn guestFn_memzero 3) 7.
Proof.
 cbn [at_fn loops routine guestFn_memzero panLang.body List.nth List.app].
 apply (CountVisit.paid (routine guestFn_memzero));[vm_compute;reflexivity|].
 intros s L. cbn [routine guestFn_memzero panLang.body].
 intros v _ _.
 pass_left. pass8.
Qed.
Theorem memeq_3 :times (at_fn guestFn_memeq 1) 3.
Proof.
 cbn [at_fn loops routine guestFn_memeq panLang.body List.nth List.app].
 apply (CountVisit.paid (routine guestFn_memeq));[vm_compute;reflexivity|].
 intros s L. cbn [routine guestFn_memeq panLang.body].
 intros v _ _.
 apply choose_left;[|vm_compute;reflexivity]. split;[|exact Logic.I]. do 3 pass_left. pass32.
Qed.
Theorem memeq_7 :times (at_fn guestFn_memeq 3) 7.
Proof.
 cbn [at_fn loops routine guestFn_memeq panLang.body List.nth List.app].
 apply (CountVisit.paid (routine guestFn_memeq));[vm_compute;reflexivity|].
 intros s L. cbn [routine guestFn_memeq panLang.body].
 intros v _ _.
 pass_left. pass8.
Qed.
