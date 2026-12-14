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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit CallProof SiteCheck SiteScan CellVars ScalarArgs FrameFields BitCount Length256 CountBits PowerArgs SmallBits PairBits Horner.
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

Definition interval n w := ((1<=?w2n (w:word 64)) && (w2n w<=?n))%bool.
Definition four id n f (es:list (exp 64)) :=if decide (f=id) then
 match es with [_;panLang.Const w;_;_]=>interval n w|_=>false end else true.
Definition five id n f (es:list (exp 64)) :=if decide (f=id) then
 match es with [_;_;panLang.Const w;_;_]=>interval n w|_=>false end else true.
Theorem iso_horner_fp:times (at_fn guestFn_iso_horner_fp 0) (16-1).
Proof.
 cbn [at_fn loops routine guestFn_iso_horner_fp panLang.body List.nth List.app].
 eapply (SiteScan.attained _ (four (strlit "iso_horner_fp") 16)).
 2:apply CountVisit.single.
 apply (SiteScan.run _ _ (strlit "iso_horner_fp") (routine guestFn_iso_horner_fp));[vm_compute;reflexivity|vm_compute;reflexivity|].
 intros es vs s p loc ret X H F L.
 unfold four in X. destruct (decide _) in X;[|contradiction].
 destruct es as [|a1 [|arg [|a2 [|a3 [|u vs0]]]]];try discriminate X;destruct arg;try discriminate X.
 apply Bool.andb_true_iff in X as [A B]. apply N.leb_le in A,B.
 cbn [OPT_MMAP eval] in H.
 destruct (eval s a1),(eval s a2),(eval s a3);try discriminate H.
 injection H as <-.
 unfold lookup_code in F;rewrite code_iso_horner_fp in F. cbn [binding guestFn_iso_horner_fp] in F.
 destruct (_ && _)%bool in F;[|discriminate F]. injection F as <- <- <-.
 intros arg0 _ _ v1a _ _.
 match goal with |- scan _ _ ?g=>assert (R:has Horner.length w g) end.
 { do 2 (apply FrameFields.other;[discriminate|]). unfold Horner.length. at_arg;contradiction. }
 apply choose_left;[|vm_compute;reflexivity].
 eapply (Horner.scan_one _ _ 16);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|apply CountVisit.single|exact R|lia].
Qed.
Theorem iso_horner_fp2:times (at_fn guestFn_iso_horner_fp2 0) (4-1).
Proof.
 cbn [at_fn loops routine guestFn_iso_horner_fp2 panLang.body List.nth List.app].
 eapply (SiteScan.attained _ (five (strlit "iso_horner_fp2") 4)).
 2:apply CountVisit.single.
 apply (SiteScan.run _ _ (strlit "iso_horner_fp2") (routine guestFn_iso_horner_fp2));[vm_compute;reflexivity|vm_compute;reflexivity|].
 intros es vs s p loc ret X H F L.
 unfold five in X. destruct (decide _) in X;[|contradiction].
 destruct es as [|a1 [|a2 [|arg [|a3 [|a4 [|u vs0]]]]]];try discriminate X;destruct arg;try discriminate X.
 apply Bool.andb_true_iff in X as [A B]. apply N.leb_le in A,B.
 cbn [OPT_MMAP eval] in H.
 destruct (eval s a1),(eval s a2),(eval s a3),(eval s a4);try discriminate H.
 injection H as <-.
 unfold lookup_code in F;rewrite code_iso_horner_fp2 in F. cbn [binding guestFn_iso_horner_fp2] in F.
 destruct (_ && _)%bool in F;[|discriminate F]. injection F as <- <- <-.
 intros vs0 arg0 u0 _ _ vs1 va u1 _ _ vs2 vb u2 _ _.
 split;[apply Lexical.quiet;vm_compute;reflexivity|intros t1 Y].
 intros v0a _ _.
 match goal with |- scan _ _ ?g=>assert (R:has Horner.length w g) end.
 { apply FrameFields.other;[discriminate|]. eapply no_store;[|exact Y].
   do 3 (apply CellVars.later;[discriminate|]). unfold Horner.length. at_arg;contradiction. }
 apply choose_left;[|vm_compute;reflexivity].
 eapply (Horner.scan_one _ _ 4);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|apply CountVisit.single|exact R|lia].
Qed.
