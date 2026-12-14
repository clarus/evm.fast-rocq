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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit CallProof SiteCheck SiteScan CellVars ScalarArgs FrameFields BitCount Length256 CountBits .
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

Definition three id n f (es:list (exp 64)) :=if decide (f=id) then
 match es with [_;_;panLang.Const w]=>w2n w<=?n | _=>false end else true.
Lemma args3 id n es s vs :three id n id es=true->
 OPT_MMAP (eval s) es=Some vs->
 exists vo vv w,vs=[vo;vv;V w] /\ w2n w<=n.
Proof.
 unfold three. destruct (decide _);[|contradiction].
 destruct es as [|x [|y [|arg [|u vs0]]]];try discriminate;destruct arg;try discriminate.
 intros H E. apply N.leb_le in H. cbn [OPT_MMAP eval] in E.
 destruct (eval s x),(eval s y);try discriminate E.
 injection E as <-. repeat eexists;auto.
Qed.
Lemma times64 s v w x n :has x w s->w2n w<=n->n<=44->
 eval s (Panop Mul [ref x;lit 64])=Some v->
 exists d,v=V d /\ w2n d<=n*64.
Proof.
 intros H B N0 E. assert (T:WordData.gives s (Panop Mul [ref x;lit 64]) (word_mul w (W 64))).
 { apply (mul_eval s (ref x) 64). exists w;split;[exact H|reflexivity]. }
 unfold WordData.gives in T;rewrite T in E. injection E as <-. eexists;split;[reflexivity|].
 rewrite <- (id_n w) at 1. unfold W. rewrite word_mul_n2w,w2n_n2w.
 change (dimword 64) with (2^64). rewrite N.mod_small;lia.
Qed.
Ltac at_arg:=
 unfold has;cbn [Meter.entry set_locals locals];repeat rewrite (proj2 (FUPDATE_LIST_THM _));
 rewrite (proj1 (FUPDATE_LIST_THM _));repeat (rewrite FLOOKUP_UPDATE;destruct (decide _);try discriminate;try reflexivity).
Local Transparent installed.
Lemma code_fq12_pow_words : FLOOKUP installed (strlit "fq12_pow_words")=binding guestFn_fq12_pow_words.
Proof. exact (eq_refl (binding guestFn_fq12_pow_words) <: FLOOKUP installed (strlit "fq12_pow_words")=binding guestFn_fq12_pow_words). Qed.
Lemma code_fp2_pow : FLOOKUP installed (strlit "fp2_pow")=binding guestFn_fp2_pow.
Proof. exact (eq_refl (binding guestFn_fp2_pow) <: FLOOKUP installed (strlit "fp2_pow")=binding guestFn_fp2_pow). Qed.
Lemma code_bls_fp_pow : FLOOKUP installed (strlit "bls_fp_pow")=binding guestFn_bls_fp_pow.
Proof. exact (eq_refl (binding guestFn_bls_fp_pow) <: FLOOKUP installed (strlit "bls_fp_pow")=binding guestFn_bls_fp_pow). Qed.
Lemma code_iso_horner_fp : FLOOKUP installed (strlit "iso_horner_fp")=binding guestFn_iso_horner_fp.
Proof. exact (eq_refl (binding guestFn_iso_horner_fp) <: FLOOKUP installed (strlit "iso_horner_fp")=binding guestFn_iso_horner_fp). Qed.
Lemma code_iso_horner_fp2 : FLOOKUP installed (strlit "iso_horner_fp2")=binding guestFn_iso_horner_fp2.
Proof. exact (eq_refl (binding guestFn_iso_horner_fp2) <: FLOOKUP installed (strlit "iso_horner_fp2")=binding guestFn_iso_horner_fp2). Qed.
Lemma code_fe_neg : FLOOKUP installed (strlit "fe_neg")=binding guestFn_fe_neg.
Proof. exact (eq_refl (binding guestFn_fe_neg) <: FLOOKUP installed (strlit "fe_neg")=binding guestFn_fe_neg). Qed.
Lemma code_fe_add : FLOOKUP installed (strlit "fe_add")=binding guestFn_fe_add.
Proof. exact (eq_refl (binding guestFn_fe_add) <: FLOOKUP installed (strlit "fe_add")=binding guestFn_fe_add). Qed.
Local Opaque installed.
