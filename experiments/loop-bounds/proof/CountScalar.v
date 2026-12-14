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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit CallProof SiteCheck SiteScan CellVars ScalarArgs FrameFields .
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
Theorem g1_mul:times (at_fn guestFn_g1_mul 0) (4*64).
Proof.
 cbn [at_fn loops routine guestFn_g1_mul panLang.body List.nth List.app].
 eapply (SiteScan.attained _ (ScalarArgs.bound (strlit "g1_mul") 4)).
 2:apply CountVisit.single.
 apply (SiteScan.run _ _ (strlit "g1_mul") (routine guestFn_g1_mul));[vm_compute;reflexivity|vm_compute;reflexivity|].
 intros es vs s p loc ret X H F L.
 destruct (four_args _ _ _ _ _ X H) as (v1&v2&v3&w&->&B).
 unfold lookup_code in F;rewrite code_g1_mul in F. cbn [binding guestFn_g1_mul] in F.
 destruct (_ && _)%bool in F;[|discriminate F]. injection F as <- <- <-.
 pose proof (held s v1 v2 v3 w) as D.
 intros vs0 v0 u0 _ _ vs1 va u1 _ _ vs2 vb u2 _ _.
 split;[apply Lexical.quiet;vm_compute;reflexivity|intros t1 Y].
 assert (A:has width w t1) by (eapply no_store;[|exact Y];repeat (apply CellVars.later;[discriminate|]);exact D).
 split;[apply Lexical.quiet;vm_compute;reflexivity|intros t2 Z].
 assert (R:has width w t2) by (eapply no_store;[exact A|exact Z]).
 intros vi J _ vu _ _. destruct (times64 _ _ _ _ R B ltac:(lia) J) as (d&->&U).
 apply choose_left;[|vm_compute;reflexivity].
 eapply CountVisit.down;[vm_compute;reflexivity|vm_compute;reflexivity|apply CountVisit.single| |exact U].
 apply FrameFields.other;[discriminate|apply WordData.local].
Qed.
Theorem g2_mul:times (at_fn guestFn_g2_mul 0) (10*64).
Proof.
 cbn [at_fn loops routine guestFn_g2_mul panLang.body List.nth List.app].
 eapply (SiteScan.attained _ (ScalarArgs.bound (strlit "g2_mul") 10)).
 2:apply CountVisit.single.
 apply (SiteScan.run _ _ (strlit "g2_mul") (routine guestFn_g2_mul));[vm_compute;reflexivity|vm_compute;reflexivity|].
 intros es vs s p loc ret X H F L.
 destruct (four_args _ _ _ _ _ X H) as (v1&v2&v3&w&->&B).
 unfold lookup_code in F;rewrite code_g2_mul in F. cbn [binding guestFn_g2_mul] in F.
 destruct (_ && _)%bool in F;[|discriminate F]. injection F as <- <- <-.
 pose proof (held s v1 v2 v3 w) as D.
 intros vs0 v0 u0 _ _ vs1 va u1 _ _.
 split;[apply Lexical.quiet;vm_compute;reflexivity|intros t1 Y].
 assert (A:has width w t1) by (eapply no_store;[|exact Y];repeat (apply CellVars.later;[discriminate|]);exact D).
 rename A into R.
 intros vi J _ vu _ _. destruct (times64 _ _ _ _ R B ltac:(lia) J) as (d&->&U).
 apply choose_left;[|vm_compute;reflexivity].
 eapply CountVisit.down;[vm_compute;reflexivity|vm_compute;reflexivity|apply CountVisit.single| |exact U].
 apply FrameFields.other;[discriminate|apply WordData.local].
Qed.
