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
From Candidate.Round Require Import Mapped Charge Meter MeterCall Invoice SliceScan HeaderTotal Bindings.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D E:Policy) (m:Table).
Definition graft D E f := policy
 (fun g=>if decide (f=g) then inspect D else calls E g) (repeats E).
Lemma add D E m f fn b : valid E m -> FLOOKUP installed f=binding fn ->
 cost D (routine fn) b -> valid (graft D E f) (freshPrice m f b).
Proof.
 intros M H A g c V. unfold freshPrice in V.
 destruct (decide _) as [X|X].
 - subst g. injection V as V;subst c. eapply Meter.assign;[exact H|].
   cbn [graft calls];destruct (decide _);[exact A|congruence].
 - specialize (M _ _ V). intros args p loc ret L.
   cbn [graft calls]. destruct (decide _);[contradiction|apply M with args loc ret;exact L].
Qed.
Definition above D f := policy
 (fun g=>if decide (f=g) then inspect D else none) none.
Definition only f b := freshPrice (fun _=>None) f b.
Lemma one D f fn b : FLOOKUP installed f=binding fn ->
 cost D (routine fn) b -> valid (above D f) (only f b).
Proof.
 intros A B. apply Meter.insert;[apply existing,Charge.empty|].
 exact (propagate D f none fn b A B).
Qed.
Definition path : Table := freshPrice sliced (strlit "validate_headers") HeaderTotal.price.
Lemma path_ok : menu path.
Proof. exact (Charge.insert _ _ _ sliced_ok HeaderTotal.headers). Qed.
Definition cutoff := 100000000000000000000000.
Definition checked := bill path cutoff.
Definition block := select path cutoff dropped.
Definition verify := select path cutoff none.
Lemma block_ok : valid block checked.
Proof. exact (eligible _ _ _ path_ok). Qed.
Lemma verify_ok : valid verify checked.
Proof. exact (eligible _ _ _ path_ok). Qed.
Definition blockPrice := Eval vm_compute in (Invoice.price allLoops checked (routine guestFn_execute_block)).
Definition carried := match blockPrice with Some n=>n | _=>0 end.
Theorem inside_block : cost block (routine guestFn_execute_block) carried.
Proof. eapply Invoice.priced;[exact block_ok|apply all_ok;reflexivity|vm_compute;reflexivity]. Qed.
Definition blockName := strlit "execute_block".
Definition outer := graft block verify blockName.
Definition augmented := freshPrice checked blockName carried.
Theorem outer_ok : valid outer augmented.
Proof. eapply add;[exact verify_ok|exact code_execute_block|exact inside_block]. Qed.
Eval vm_compute in carried.
