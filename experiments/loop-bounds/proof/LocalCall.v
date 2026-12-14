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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Definition local_fn f := forall (vs:list (v 64)) p loc ret,
 lookup_code installed f vs=Some (p,(loc,ret))->pure p.
Lemma bind f fn : FLOOKUP installed f=binding fn->pure (routine fn)->local_fn f.
Proof.
 intros A B xs p loc ret L. unfold lookup_code in L;rewrite A in L.
 destruct fn;try discriminate L. unfold binding in L;destruct (_ && _)%bool;[|discriminate L].
 injection L as H U V;subst;exact B.
Qed.
Lemma returned f vs s r t : local_fn f->proper s->from s f vs r t->
 (exists v,r=Some (panSem.Return v)) /\ memory t=memory s.
Proof.
 intros M C (p&loc&ret&L&E&R).
 destruct (M _ _ _ _ L (entry s loc) (entry s loc) _ _ _ _ C C eq_refl E E)
   as [_ [_ [H Q]]]. split;[destruct r as [[]|];try contradiction;eauto|exact H].
Qed.
Lemma functional f vs s r t u z h : local_fn f->proper s->proper u->
 from s f vs r t->from u f vs z h->r=z.
Proof.
 intros M P Q (p&l&ret&L&E&R) (q&k&other&K&F&S).
 rewrite L in K;injection K as X Y Z;subst q k other.
 exact (proj1 (M _ _ _ _ L (entry s l) (entry u l) _ _ _ _ P Q eq_refl E F)).
Qed.
Definition value f (args:list (v 64)) v := exists s t,proper s /\ from s f args (Some (panSem.Return v)) t.
Lemma unique f args v v2 : local_fn f->value f args v->value f args v2->v=v2.
Proof.
 intros M (s&t&P&A) (u&h&Q&B). pose proof (functional _ _ _ _ _ _ _ _ M P Q A B);congruence.
Qed.
Lemma align f xs s u r t z h : local_fn f->LocalExpr.arguments xs=true->
 proper s -> proper u ->locals s=locals u ->actual s f xs r t ->actual u f xs z h ->
 exists v,r=Some (panSem.Return v) /\ z=Some (panSem.Return v) /\ memory t=memory s.
Proof.
 intros M K P Q L (a&A&E) (b&B&F).
 rewrite (LocalExpr.args _ K _ _ L) in A. rewrite B in A;injection A as ->.
 destruct (returned _ _ _ _ _ M P E) as [(v&V) H].
 exists v. rewrite <-(functional _ _ _ _ _ _ _ _ M P Q E F). auto.
Qed.
Lemma call dest f xs : local_fn f->LocalExpr.arguments xs=true->
 (match dest with Some (Some (Global,_))=>False|_=>True end)->
 pure (syntax dest f xs).
Proof.
 intros M K D s u r t z h P Q L E F.
 destruct (direct _ _ _ _ _ _ P E) as (a&b&A&B).
 destruct (direct _ _ _ _ _ _ Q F) as (c&d&C&G).
 destruct (align _ _ _ _ _ _ _ _ M K P Q L A C) as (v&X&Y&H).
 subst b d. destruct B as [(e&W&J)|[W _]], G as [(j&V&T)|[V _]];try contradiction.
 injection W as W;injection V as V;subst e j.
 destruct dest as [[[kind x]|]|];try destruct kind;try contradiction;
 destruct J as [-> ->],T as [-> ->];repeat split;try assumption;apply set_eq,L.
Qed.
Lemma dec_call x sh f xs p : local_fn f->LocalExpr.arguments xs=true->pure p->
 pure (DecCall x sh f xs p).
Proof.
 intros M K D s u r t z h P Q L E F.
 destruct (binding_run _ _ _ _ _ _ _ _ P E) as (a&b&A&B).
 destruct (binding_run _ _ _ _ _ _ _ _ Q F) as (c&d&C&G).
 destruct (align _ _ _ _ _ _ _ _ M K P Q L A C) as (v&X&Y&H).
 subst b d. destruct B as [(e&m&W&_&J&->)|[W _]], G as [(j&n&V&_&T&->)|[V _]];try contradiction.
 injection W as W;injection V as V;subst e j.
 destruct A as (as1&_&E1),C as (as2&_&E2).
 apply restore_eq;[exact L|].
 assert (Y:locals (later s x v a)=locals (later u x v c)) by (apply set_eq;exact L).
 destruct (D (later s x v a) (later u x v c) _ _ _ _
   (from_end _ _ _ _ _ P E1) (from_end _ _ _ _ _ Q E2) Y J T) as [W [B [V Z]]].
 change (memory m=memory a) in V. unfold agree;rewrite <-H;auto.
Qed.
