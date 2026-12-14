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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit CallProof SiteCheck SiteScan CellVars ScalarArgs FrameFields BitCount Length256 CountBits LoopCases PaintCode TailLimit .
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

(** The earlier test failed at i+32. After three 8-byte iterations the
    next test is at the same word, even if a word addition wrapped. *)
Lemma at_most p:motion (Plus (W 8)) ix p=Some true->motion unitUp lim p=Some false->
 forall fuel s n,ended (8+n*8) s->tally fuel (gate 8) p Population.single s<=n.
Proof.
 intros M A. induction fuel as [|m IH];intros s n (w&v&X&Y&L);[apply N.le_0_l|].
 cbn [tally]. destruct (eval s (gate 8)) as [[[u]| | ]|] eqn:V0;try apply N.le_0_l.
 destruct (read _ _ _ V0) as (w1&v1&X1&Y1&B).
 unfold has in X1,Y1,X,Y;rewrite X in X1;rewrite Y in Y1;injection X1 as <-;injection Y1 as <-.
 change (W 0) with (n2w 0:word 64) in B.
 destruct (negb (bool_decide (u=n2w 0))) eqn:T;[|apply N.le_0_l].
 assert (P:0<n).
 { destruct n;[|lia]. change (w2n v<w2n (plus w 8)) in L.
   rewrite (proj2 (N.ltb_lt _ _) L) in B;discriminate. }
 destruct (clock s=?0);[apply N.le_0_l|].
 destruct (evaluate (p,dec_clock s)) as [z0 t] eqn:E.
 unfold Population.single. destruct (onward z0) eqn:O;[|lia].
 assert (R:Motion.returns z0) by (destruct z0 as [[]|];try discriminate O;exact Logic.I).
 pose proof (proj2 (MotionProof.sound _ _ _ _ M w (dec_clock s) _ _ X E R)) as J.
 pose proof (proj2 (MotionProof.sound _ _ _ _ A v (dec_clock s) _ _ Y E R)) as K.
 assert (D:ended (8+(n-1)*8) t).
 { exists (plus w 8),v. split;[exact J|split;[exact K|]]. rewrite Cyclic.append.
   replace (8+(8+(n-1)*8)) with (8+n*8) by lia. exact L. }
 specialize (IH t (n-1) D). unfold Population.single in IH. lia.
Qed.
Lemma after32 xs p s:motion (Plus (W 8)) ix p=Some true->motion unitUp lim p=Some false->
 unused xs p=true->Allowances.cap xs (While (gate 8) p)=Some 3->ended 32 s->scan xs (While (gate 8) p) s.
Proof.
 intros M A Z D H L. split;[|intros;apply Lexical.quiet,Z].
 intros n B. rewrite D in B. injection B as <-. intros fuel. exact (at_most _ M A fuel s 3 H).
Qed.
Lemma after8 xs p s:motion unitUp ix p=Some true->motion unitUp lim p=Some false->
 unused xs p=true->Allowances.cap xs (While (cond 1) p)=Some 7->ended 8 s->scan xs (While (cond 1) p) s.
Proof.
 intros M A Z D (w&v&X&Y&L). eapply (earned _ _ _ (Rise false ix (ref lim)));[|exact Z|exact D|].
 - change (plan (Cmp Lower (ref ix) (ref lim)) p=Some (Rise false ix (ref lim))). unfold plan,Credits.choose,Credits.steps,ref. rewrite M;reflexivity.
 - cbn [Credits.credit]. rewrite (value_has _ _ _ _ X). unfold end_index.
   cbn [fixed ref]. rewrite A. unfold ref;cbn [eval]. unfold has in Y. rewrite Y.
   cbn [ReachGuard.index ValWord]. rewrite Cyclic.numeric_add in L.
   pose proof (N.mod_le (w2n w+8) (2^64) ltac:(lia));lia.
Qed.
