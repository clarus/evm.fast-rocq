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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit CallProof SiteCheck SiteScan CellVars ScalarArgs FrameFields BitCount Length256 CountBits PowerArgs.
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
Import PowerArgs.
Theorem fq12_pow_words:times (at_fn guestFn_fq12_pow_words 0) (44*64).
Proof.
 cbn [at_fn loops routine guestFn_fq12_pow_words panLang.body List.nth List.app].
 eapply (SiteScan.attained _ (ScalarArgs.bound (strlit "fq12_pow_words") 44)).
 2:apply CountVisit.single.
 apply (SiteScan.run _ _ (strlit "fq12_pow_words") (routine guestFn_fq12_pow_words));[vm_compute;reflexivity|vm_compute;reflexivity|].
 intros es vs s p loc ret X H F L.
 destruct (four_args _ _ _ _ _ X H) as (v1&v2&v3&w&->&B).
 unfold lookup_code in F;rewrite code_fq12_pow_words in F. cbn [binding guestFn_fq12_pow_words] in F.
 destruct (_ && _)%bool in F;[|discriminate F]. injection F as <- <- <-.

 split;[apply Lexical.quiet;vm_compute;reflexivity|intros t1 Y].
 intros v _ _.
 match goal with |- scan _ _ ?g=>assert (R:has (strlit "nw") w g) end.
 { apply FrameFields.other;[discriminate|]. eapply no_store;[|exact Y]. at_arg;contradiction. }

 intros vi J _. destruct (PowerArgs.times64 _ _ _ _ _ R B ltac:(lia) J) as (d&->&U).
 apply choose_left;[|vm_compute;reflexivity].
 eapply CountVisit.down;[vm_compute;reflexivity|vm_compute;reflexivity|apply CountVisit.single| |exact U].
 apply WordData.local.
Qed.
Theorem fp2_pow:times (at_fn guestFn_fp2_pow 0) (12*64).
Proof.
 cbn [at_fn loops routine guestFn_fp2_pow panLang.body List.nth List.app].
 eapply (SiteScan.attained _ (ScalarArgs.bound (strlit "fp2_pow") 12)).
 2:apply CountVisit.single.
 apply (SiteScan.run _ _ (strlit "fp2_pow") (routine guestFn_fp2_pow));[vm_compute;reflexivity|vm_compute;reflexivity|].
 intros es vs s p loc ret X H F L.
 destruct (four_args _ _ _ _ _ X H) as (v1&v2&v3&w&->&B).
 unfold lookup_code in F;rewrite code_fp2_pow in F. cbn [binding guestFn_fp2_pow] in F.
 destruct (_ && _)%bool in F;[|discriminate F]. injection F as <- <- <-.

 intros vs0 v0 u0 _ _ vs1 va u1 _ _ vs2 vb u2 _ _.
 split;[apply Lexical.quiet;vm_compute;reflexivity|intros t1 Y].
 split;[apply Lexical.quiet;vm_compute;reflexivity|intros t2 Z].
 intros v0a _ _.
 match goal with |- scan _ _ ?g=>assert (R:has (strlit "n") w g) end.
 { apply FrameFields.other;[discriminate|]. eapply no_store;[|exact Z]. eapply no_store;[|exact Y].
   do 3 (apply CellVars.later;[discriminate|]). at_arg;contradiction. }

 intros vi J _. destruct (PowerArgs.times64 _ _ _ _ _ R B ltac:(lia) J) as (d&->&U).
 apply choose_left;[|vm_compute;reflexivity].
 eapply CountVisit.down;[vm_compute;reflexivity|vm_compute;reflexivity|apply CountVisit.single| |exact U].
 apply WordData.local.
Qed.
Theorem bls_fp_pow:times (at_fn guestFn_bls_fp_pow 0) (6*64).
Proof.
 cbn [at_fn loops routine guestFn_bls_fp_pow panLang.body List.nth List.app].
 eapply (SiteScan.attained _ (three (strlit "bls_fp_pow") 6)).
 2:apply CountVisit.single.
 apply (SiteScan.run _ _ (strlit "bls_fp_pow") (routine guestFn_bls_fp_pow));[vm_compute;reflexivity|vm_compute;reflexivity|].
 intros es vs s p loc ret X H F L.
 destruct (args3 _ _ _ _ _ X H) as (v1&v2&w&->&B).
 unfold lookup_code in F;rewrite code_bls_fp_pow in F. cbn [binding guestFn_bls_fp_pow] in F.
 destruct (_ && _)%bool in F;[|discriminate F]. injection F as <- <- <-.

 intros v0 _ _ v1a _ _.
 match goal with |- scan _ _ ?g=>assert (R:has (strlit "n") w g) end.
 { do 2 (apply FrameFields.other;[discriminate|]). at_arg;contradiction. }

 intros vi J _. destruct (PowerArgs.times64 _ _ _ _ _ R B ltac:(lia) J) as (d&->&U).
 apply choose_left;[|vm_compute;reflexivity].
 eapply CountVisit.down;[vm_compute;reflexivity|vm_compute;reflexivity|apply CountVisit.single| |exact U].
 apply WordData.local.
Qed.
