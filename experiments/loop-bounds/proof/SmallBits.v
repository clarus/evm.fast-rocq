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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances .
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit CallProof SiteCheck SiteScan CellVars ScalarArgs FrameFields BitCount Length256 CountBits .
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

Lemma rise xs p n s w x (a:varname) :
 plan (Cmp Lower (ref x) (ref a)) p=Some (Rise false x (ref a))->
 fixed p (ref a)=true->unused xs p=true->
 cap xs (While (Cmp Lower (ref x) (ref a)) p)=Some n->
 has a w s->w2n w<=n->
 scan xs (While (Cmp Lower (ref x) (ref a)) p) s.
Proof.
 intros M R Z Y H B.
 eapply earned;[exact M|exact Z|exact Y|].
 cbn [Credits.credit]. unfold end_index. rewrite R. unfold has in H.
 cbn [eval ref]. rewrite H. cbn [ReachGuard.index ValWord]. lia.
Qed.
Theorem fq_mul_small :times (at_fn guestFn_fq_mul_small 0) 64.
Proof.
 cbn [at_fn loops routine guestFn_fq_mul_small panLang.body List.nth List.app].
 apply (CountVisit.paid (routine guestFn_fq_mul_small));[vm_compute;reflexivity|].
 intros s L. pose proof (Seen.ok _ _ L) as P.
 cbn [routine guestFn_fq_mul_small panLang.body].

 intros v _ _ vs v1 u _ F.
 destruct (BitCount.spec _ _ _ _ F) as (w&->&B).
 apply choose_left;[|vm_compute;reflexivity].
 eapply CountVisit.down;[vm_compute;reflexivity|vm_compute;reflexivity|apply CountVisit.single| |exact B].
 apply WordData.local.
Qed.
Theorem u256_to_be_min :times (at_fn guestFn_u256_to_be_min 0) 32.
Proof.
 cbn [at_fn loops routine guestFn_u256_to_be_min panLang.body List.nth List.app].
 apply (CountVisit.paid (routine guestFn_u256_to_be_min));[vm_compute;reflexivity|].
 intros s L. pose proof (Seen.ok _ _ L) as P.
 cbn [routine guestFn_u256_to_be_min panLang.body].

 intros vs v u _ F.
 destruct (Length256.byte_size _ _ _ _ P F) as (w&->&B).
 intros v0 _ _. apply choose_left;[|vm_compute;reflexivity].
 eapply rise;[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|apply CountVisit.single| |exact B].
 apply FrameFields.other;[discriminate|apply WordData.local].
Qed.
Theorem u256_exp :times (at_fn guestFn_u256_exp 0) 256.
Proof.
 cbn [at_fn loops routine guestFn_u256_exp panLang.body List.nth List.app].
 apply (CountVisit.paid (routine guestFn_u256_exp));[vm_compute;reflexivity|].
 intros s L. pose proof (Seen.ok _ _ L) as P.
 cbn [routine guestFn_u256_exp panLang.body].

 intros v1 _ _ v2 _ _ vs v u _ F.
 destruct (Length256.bit_size _ _ _ _ P F) as (w&->&B).
 intros v0 _ _. apply choose_left;[|vm_compute;reflexivity].
 eapply rise;[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|apply CountVisit.single| |exact B].
 apply FrameFields.other;[discriminate|apply WordData.local].
Qed.
