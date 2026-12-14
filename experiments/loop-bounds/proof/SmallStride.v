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

From Candidate Require Import LogicShell.
Lemma stride p x (b0 k:N) :0<k->b0+k<2^63->motion (Plus (n2w k)) x p=Some true->
 forall fuel s,number x s<2^63->
 tally fuel (low_test x b0) p Population.single s<=units false (number x s) b0 k.
Proof.
 intros P B M. induction fuel as [|m IH];intros s H;[apply N.le_0_l|].
 cbn [tally]. destruct (eval s (low_test x b0)) as [[[u]| | ]|] eqn:V0;try apply N.le_0_l.
 destruct (negb _) eqn:T;[|apply N.le_0_l]. destruct (clock s=?0) eqn:G;[apply N.le_0_l|].
 destruct (evaluate (p,dec_clock s)) as [z0 t] eqn:E.
 assert (U:enabled (low_test x b0) s) by (exists u;auto).
 destruct (for_test _ b0 s H ltac:(lia) U) as (w&W0&D&V0a).
 destruct (StrideBound.progress false _ _ k P V0a) as [A J].
 unfold Population.single. destruct (onward z0) eqn:O;[|lia].
 assert (R:Motion.returns z0) by (destruct z0 as [[]|];try discriminate O;exact Logic.I).
 pose proof (proj2 (MotionProof.sound _ _ _ _ M w (dec_clock s) _ _ W0 E R)) as K.
 assert (D1:number x t=number x s+k).
 { unfold number at 1. unfold has in K. rewrite K.
   change (w2n (plus w k)=number x s+k). rewrite Cyclic.small_add;lia. }
 specialize (IH t ltac:(lia)). rewrite D1 in IH. unfold Population.single in IH. lia.
Qed.
Lemma line xs p s:motion (Plus (n2w 8)) ix p=Some true->
 unused xs p=true->Allowances.cap xs (While (low_test ix 136) p)=Some 17->
 has ix (W 0) s->scan xs (While (low_test ix 136) p) s.
Proof.
 intros M Z Y X L. split;[|intros;apply Lexical.quiet,Z].
 intros n B. rewrite Y in B. injection B as <-. intros fuel.
 assert (D:number ix s=0) by (unfold number,has in *;rewrite X;reflexivity).
 eapply N.le_trans;[exact (stride _ _ 136 8 ltac:(lia) ltac:(lia) M fuel s ltac:(lia))|].
 rewrite D;reflexivity.
Qed.
Theorem keccak_absorb_block0 :times (at_fn guestFn_keccak_absorb_block 0) 17.
Proof.
 cbn [at_fn loops routine guestFn_keccak_absorb_block panLang.body List.nth List.app].
 apply (CountVisit.paid (routine guestFn_keccak_absorb_block));[vm_compute;reflexivity|].
 intros s L. pose proof (Seen.ok _ _ L) as P.
 cbn [routine guestFn_keccak_absorb_block panLang.body].

 intros v V0 _. injection V0 as <-. apply choose_left;[|vm_compute;reflexivity].
 split;[|apply Lexical.quiet;vm_compute;reflexivity].
 apply line;[vm_compute;reflexivity|vm_compute;reflexivity|apply CountVisit.single|apply WordData.local].
Qed.
Theorem keccak_absorb_block1 :times (at_fn guestFn_keccak_absorb_block 1) 17.
Proof.
 cbn [at_fn loops routine guestFn_keccak_absorb_block panLang.body List.nth List.app].
 apply (CountVisit.paid (routine guestFn_keccak_absorb_block));[vm_compute;reflexivity|].
 intros s L. pose proof (Seen.ok _ _ L) as P.
 cbn [routine guestFn_keccak_absorb_block panLang.body].

 intros v V0 _. injection V0 as <-. apply choose_left;[|vm_compute;reflexivity].
 split;[apply Lexical.quiet;vm_compute;reflexivity|].
 apply line;[vm_compute;reflexivity|vm_compute;reflexivity|apply CountVisit.single|apply WordData.local].
Qed.
