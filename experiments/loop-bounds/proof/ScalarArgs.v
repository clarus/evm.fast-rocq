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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit CallProof SiteCheck SiteScan CellVars .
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

Definition bound id n f (es:list (exp 64)) :=if decide (f=id) then
 match es with [_;_;_;panLang.Const w]=>w2n w<=?n | _=>false end else true.
Lemma four_args id n es s vs :bound id n id es=true->
 OPT_MMAP (eval s) es=Some vs->
 exists vo vs1 vv w,vs=[vo;vs1;vv;V w] /\ w2n w<=n.
Proof.
 unfold bound. destruct (decide _);[|contradiction].
 destruct es as [|x [|y [|z [|arg [|u vs0]]]]];try discriminate;destruct arg;try discriminate.
 intros H E. apply N.leb_le in H. cbn [OPT_MMAP eval] in E.
 destruct (eval s x),(eval s y),(eval s z);try discriminate E.
 injection E as <-. repeat eexists;auto.
Qed.
Definition width:=strlit "n".
Lemma held s v1 v2 v3 w :
 has width w (Meter.entry s (FEMPTY |++ [(strlit "r",v1);(strlit "p",v2);(strlit "kptr",v3);(width,V w)])).
Proof.
 unfold has. cbn [Meter.entry set_locals locals]. repeat rewrite (proj2 (FUPDATE_LIST_THM _)). rewrite (proj1 (FUPDATE_LIST_THM _)), FLOOKUP_UPDATE.
 destruct (decide _);[reflexivity|contradiction].
Qed.
Lemma no_store x f es s t w:has x w s->Completion.run (Call (Some (None,None)) f es) s None t->has x w t.
Proof.
 intros M H. unfold has. rewrite (Frame.call_keeps x f es s None t (proj1 H) Logic.I). exact M.
Qed.
Lemma times64 s v w n :has width w s->w2n w<=n->n<=10->
 eval s (Panop Mul [ref width;lit 64])=Some v->
 exists d,v=V d /\ w2n d<=n*64.
Proof.
 intros H B N0 E. assert (T:WordData.gives s (Panop Mul [ref width;lit 64]) (word_mul w (W 64))).
 { apply (mul_eval s (ref width) 64). exists w;split;[exact H|reflexivity]. }
 unfold WordData.gives in T;rewrite T in E. injection E as <-. eexists;split;[reflexivity|].
 rewrite <- (id_n w) at 1. unfold W. rewrite word_mul_n2w,w2n_n2w.
 change (dimword 64) with (2^64). rewrite N.mod_small;lia.
Qed.
Local Transparent installed.
Lemma code_g1_mul : FLOOKUP installed (strlit "g1_mul")=binding guestFn_g1_mul.
Proof. exact (eq_refl (binding guestFn_g1_mul) <: FLOOKUP installed (strlit "g1_mul")=binding guestFn_g1_mul). Qed.
Lemma code_g2_mul : FLOOKUP installed (strlit "g2_mul")=binding guestFn_g2_mul.
Proof. exact (eq_refl (binding guestFn_g2_mul) <: FLOOKUP installed (strlit "g2_mul")=binding guestFn_g2_mul). Qed.
Local Opaque installed.
