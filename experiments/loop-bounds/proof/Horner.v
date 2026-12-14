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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit CallProof SiteCheck SiteScan CellVars ScalarArgs FrameFields BitCount Length256 CountBits PowerArgs SmallBits PairBits .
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

Definition bound id n f (es:list (exp 64)) :=if decide (f=id) then
 match es with
 | [_;panLang.Const w;_;_]|[_;_;panLang.Const w;_;_]=>((1<=?w2n w) && (w2n w<=?n))%bool
 | _=>false end else true.
Definition coeff:=strlit "j".
Definition length:=strlit "n".
Definition stop:=Op Sub [ref length;lit 1].
Definition test:=Cmp Lower (ref coeff) stop.
Definition left n s:=n-1-Credits.value false coeff s.
Lemma iterations n p:motion unitUp coeff p=Some true->motion unitUp length p=Some false->
 forall fuel s w,has length w s->1<=w2n w<=n->
 tally fuel test p Population.single s<=left n s.
Proof.
 intros M A. induction fuel as [|m IH];intros s w H B;[apply N.le_0_l|].
 cbn [tally]. destruct (eval s test) as [[[z]| | ]|] eqn:W0;try apply N.le_0_l.
 destruct (negb _) eqn:T;[|apply N.le_0_l]. destruct (clock s=?0) eqn:G;[apply N.le_0_l|].
 destruct (evaluate (p,dec_clock s)) as [u t] eqn:E.
 assert (U:enabled test s) by (exists z;auto).
 destruct (ReachGuard.test false (ref coeff) stop s U) as (a0&b0&X&Y&L).
 pose proof (w2n_lt w) as D. change (w2n w<2^64) in D.
 pose proof (WordData.sub_n _ _ _ _ _ (as_n _ _ _ (var _ _ _ H)) (lit_ok s 1) ltac:(lia) D) as Z.
 unfold stop in Y. unfold gives in Z. rewrite Z in Y. injection Y as Y. subst b0.
 change (w2n a0<w2n (W (w2n w-1))) in L.
 unfold W in L. rewrite w2n_n2w in L. change (dimword 64) with (2^64) in L. rewrite N.mod_small in L by lia.
 unfold left,Population.single. rewrite (value_has false _ _ _ X). cbn [ReachGuard.index].
 destruct (onward u) eqn:O;[|lia].
 assert (R:Motion.returns u) by (destruct u as [[]|];try discriminate O;exact Logic.I).
 pose proof (proj2 (MotionProof.sound unitUp coeff p true M a0 (dec_clock s) _ _ X E R)) as J.
 pose proof (proj2 (MotionProof.sound unitUp length p false A w (dec_clock s) _ _ H E R)) as K.
 specialize (IH t w K B). unfold left,Population.single in IH.
 rewrite (value_has false _ _ _ J) in IH. cbn [change_word unitUp] in IH.
 rewrite ReachGuard.advance in IH by (change (w2n a0<2^64-1);lia).
 cbn [ReachGuard.index] in IH. lia.
Qed.
Lemma scan_one xs p n s w:
 motion unitUp coeff p=Some true->motion unitUp length p=Some false->
 unused xs p=true->cap xs (While test p)=Some (n-1)->
 has length w s->1<=w2n w<=n->scan xs (While test p) s.
Proof.
 intros M A Z D H B L;split;[|intros;apply Lexical.quiet,Z].
 intros k K. rewrite D in K;injection K as <-. intros fuel.
 eapply N.le_trans;[exact (iterations _ _ M A fuel _ _ H B)|]. unfold left;lia.
Qed.
