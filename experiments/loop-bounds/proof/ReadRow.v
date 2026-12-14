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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit FrameFields CellVars Quartet LoopCases ZeroScan .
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
Import Completion WordData.
Implicit Types (x y:exp 64) (d:N) (f:funname).

Definition row key d := Op Add [ref key;Panop Mul [ref CountVisit.ix;lit d]].
Lemma progress key d p :motion unitUp key p=Some false->
 motion (Plus (n2w 1)) CountVisit.ix p=Some true ->shifts p (row key d) d.
Proof.
 intros M A. rewrite <- (N.mul_1_l d) at 2. rewrite <- (N.add_0_l (1*d)) at 1.
 apply sum_shifts;[apply fixed_var,M|apply mul_shifts,shift_var,A].
Qed.
Lemma ongoing p s r t :evaluate (p,s)=(r,t)->stays r->run p s r t.
Proof. intros E K. split;[exact E|destruct r as [[]|];try contradiction;split;discriminate]. Qed.
Lemma first_word s e v:proper s->eval s (panLang.Load Quartet.four e)=Some v->
 reads s e.
Proof.
 intros P E. cbn [eval] in E. destruct (eval s e) as [[[w]| | ]|] eqn:A;try discriminate E.
 exists w. split;[exact A|]. apply (word_mapped s w P).
 cbn [Quartet.four is_wf_shape mem_load mem_load_f size_of_sh_with_ctxt] in E.
 repeat match type of E with context[if ?k then _ else _] => destruct k;try discriminate E end;assumption.
Qed.
Lemma auth p qv x:touch
 (Dec (strlit "auth") One x (Dec (strlit "authority") One (lit 0)
   (Dec qv Quartet.four (panLang.Load Quartet.four (Op Add [ref (strlit "auth");lit 0])) p))) x.
Proof.
 intros s P r t E H. destruct (Unpack.scope _ _ _ _ _ _ _ (ongoing _ _ _ _ E H))
  as (v&u&X&A&F&_). destruct v as [[w]| |];try discriminate A.
 destruct (Unpack.scope _ _ _ _ _ _ _ F) as (v0&m&_&_&G&_).
 destruct (Unpack.scope _ _ _ _ _ _ _ G) as (v1&l&J&_).
 match type of J with eval ?s1 _=_ =>destruct (first_word s1 _ _ P J) as (a&B&C) end.
 apply sum_eval in B as (c&b&T&Y&->). injection Y as <-.
 assert (U:c=w).
 { match type of T with eval ?s1 _=_ => assert (K:has (strlit "auth") w s1)
    by (apply FrameFields.other;[discriminate|apply WordData.local]) end.
   unfold has in K. cbn [eval ref] in T. rewrite K in T. injection T;auto. }
 subst c. rewrite (proj1 WORD_ADD_0) in C. exists w;auto.
Qed.
Theorem delegation : times (at_fn guestFn_set_delegation 0) (slots 120).
Proof.
 cbn [at_fn loops routine guestFn_set_delegation panLang.body List.nth List.app].
 eapply (DispatchCount.stride _ _ (row (strlit "auths") 120) 120).
 - unfold hi;lia.
 - apply auth.
 - apply progress;vm_compute;reflexivity.
Qed.
Eval vm_compute in (slots 120,slots 160,slots 192,slots 288,slots 384).
