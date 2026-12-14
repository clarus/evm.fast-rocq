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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit Length256.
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

Definition length := strlit "len".
Lemma up xs p n s w :
 plan (Cmp Lower (ref ix) (ref length)) p=Some (Rise false ix (ref length))->
 fixed p (ref length)=true->unused xs p=true->
 cap xs (While (Cmp Lower (ref ix) (ref length)) p)=Some n->
 has length w s->w2n w<=n->
 scan xs (While (Cmp Lower (ref ix) (ref length)) p) s.
Proof.
 intros M R Z Y H B.
 eapply earned;[exact M|exact Z|exact Y|].
 cbn [Credits.credit]. unfold end_index. rewrite R. unfold has in H.
 cbn [eval ref]. rewrite H. cbn [ReachGuard.index ValWord]. lia.
Qed.
Theorem ecp_mul : times (at_fn guestFn_ecp_mul 0) 256.
Proof.
 cbn [at_fn loops routine guestFn_ecp_mul panLang.body List.nth List.app].
 apply (paid (routine guestFn_ecp_mul));[vm_compute;reflexivity|].
 intros s L. pose proof (Seen.ok _ _ L) as P.
 cbn [routine guestFn_ecp_mul panLang.body].
 intros v _ _ vs v1 u1 _ F1 vs2 v2 u2 _ F2 vs3 v3 u3 _ F3.
 pose proof (from_end _ _ _ _ _ P F1) as P1.
 pose proof (from_end _ _ _ _ _ P1 F2) as P2.
 pose proof (from_end _ _ _ _ _ P2 F3) as P3.
 split;[apply quiet;vm_compute;reflexivity|intros u4 H].
 assert (P4:proper u4) by (eapply outcome_ok;[|exact H];exact P3).
 split;[apply quiet;vm_compute;reflexivity|intros u5 J].
 intros vs6 v6 u6 W0 F.
 destruct (Length256.bit_size _ _ _ _ (outcome_ok _ _ _ _ P4 J) F) as (w&->&B).
 intros j G _. injection G as G;subst j. apply choose_left;[|vm_compute;reflexivity].
 eapply up;[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|apply CountVisit.single| |exact B].
 unfold has. cbn [set_var set_locals locals Meter.later]. rewrite FLOOKUP_UPDATE.
 destruct (decide _);[discriminate|apply WordData.local].
Qed.
