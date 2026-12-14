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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit CallProof SiteCheck SiteScan CellVars ScalarArgs FrameFields BitCount Length256 CountBits PairMaximum.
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

Lemma keep x s t p w:has x w s->motion unitUp x p=Some false->Completion.run p s None t->has x w t.
Proof. intros A M E. exact (proj2 (MotionProof.sound _ _ _ _ M _ _ _ _ A (proj1 E) Logic.I)). Qed.
Theorem p256_ec_mul2 :times (at_fn guestFn_p256_ec_mul2 0) 256.
Proof.
 cbn [at_fn loops routine guestFn_p256_ec_mul2 panLang.body List.nth List.app].
 apply (CountVisit.paid (routine guestFn_p256_ec_mul2));[vm_compute;reflexivity|].
 intros s L. pose proof (Seen.ok _ _ L) as P.
 cbn [routine guestFn_p256_ec_mul2 panLang.body].
 split;[apply Lexical.quiet;vm_compute;reflexivity|intros t1 Y].
 pose proof (outcome_ok _ _ _ _ P Y) as P1.
 intros vs1 v1 u1 _ F1 vs2 v2 u2 _ F2 vs3 v3 u3 A F3.
 destruct (Length256.bit_size _ _ _ _ P1 F1) as (w1&->&B1).
 pose proof (from_end _ _ _ _ _ P1 F1) as P2.
 destruct (Length256.bit_size _ _ _ _ P2 F2) as (w2&->&B2).
 assert (K: BitCount.small v3 256).
 { refine (PairMaximum.read _ _ _ _ _ _ _ _ B1 B2 A F3).
   - apply CellVars.later;[discriminate|apply WordData.local].
   - apply WordData.local. }
 destruct K as (w&->&B).
 match goal with |- scan _ _ ?g=>assert (R:has CountVisit.ix w g) by apply WordData.local end.

 apply choose_left;[|vm_compute;reflexivity].
 eapply CountVisit.down;[vm_compute;reflexivity|vm_compute;reflexivity|apply CountVisit.single| |exact B].

 exact R.
Qed.
Theorem ec_mul2 :times (at_fn guestFn_ec_mul2 0) 256.
Proof.
 cbn [at_fn loops routine guestFn_ec_mul2 panLang.body List.nth List.app].
 apply (CountVisit.paid (routine guestFn_ec_mul2));[vm_compute;reflexivity|].
 intros s L. pose proof (Seen.ok _ _ L) as P.
 cbn [routine guestFn_ec_mul2 panLang.body].
 split;[apply Lexical.quiet;vm_compute;reflexivity|intros t1 Y].
 pose proof (outcome_ok _ _ _ _ P Y) as P1.
 intros vs1 v1 u1 _ F1 vs2 v2 u2 _ F2 vs3 v3 u3 A F3.
 destruct (Length256.bit_size _ _ _ _ P1 F1) as (w1&->&B1).
 pose proof (from_end _ _ _ _ _ P1 F1) as P2.
 destruct (Length256.bit_size _ _ _ _ P2 F2) as (w2&->&B2).
 assert (K: BitCount.small v3 256).
 { refine (PairMaximum.read _ _ _ _ _ _ _ _ B1 B2 A F3).
   - apply CellVars.later;[discriminate|apply WordData.local].
   - apply WordData.local. }
 destruct K as (w&->&B).
 match goal with |- scan _ _ ?g=>assert (R:has CountVisit.ix w g) by apply WordData.local end.

 split;[apply Lexical.quiet;vm_compute;reflexivity|intros t2 D].

 intros vs4 v4 u4 _ _ vs5 v5 u5 _ _.
 split;[apply Lexical.quiet;vm_compute;reflexivity|intros t3 D3].
 split;[apply Lexical.quiet;vm_compute;reflexivity|intros t4 D4].
 intros vs6 v6 u6 _ _.
 split;[apply Lexical.quiet;vm_compute;reflexivity|intros t5 D5].
 intros v7 _ _ v8 _ _.
 apply choose_left;[|vm_compute;reflexivity].
 eapply CountVisit.down;[vm_compute;reflexivity|vm_compute;reflexivity|apply CountVisit.single| |exact B].

 do 2 (apply FrameFields.other;[discriminate|]).
 eapply keep;[| |exact D5]. 2:vm_compute;reflexivity.
 apply CellVars.later;[discriminate|].
 eapply no_store;[|exact D4]. eapply no_store;[|exact D3].
 do 2 (apply CellVars.later;[discriminate|]).
 eapply keep;[exact R| |exact D]. vm_compute;reflexivity.
Qed.
