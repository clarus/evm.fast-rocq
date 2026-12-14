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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit CallProof SiteCheck SiteScan CellVars ScalarArgs FrameFields BitCount Length256 CountBits LoopCases PaintCode .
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

Definition gate k:=Cmp NotLower (ref lim) (PaintCode.advance k).
Lemma read s k (z:word 64):eval s (gate k)=Some (V z)->
 exists w (n:word 64),has ix w s /\ has lim n s /\
  negb (bool_decide (z=W 0))=negb (w2n n <? w2n (plus w k)).
Proof.
 intro H. unfold gate,PaintCode.advance in H.
 cbn [eval OPT_MMAP ref lit] in H.
 destruct (FLOOKUP (locals s) lim) as [[[n]| | ]|] eqn:N,
          (FLOOKUP (locals s) ix) as [[[w]| | ]|] eqn:I;try discriminate H.
 exists w,n;split;[exact I|split;[exact N|]].
 pose proof (WordData.compare s NotLower _ _ _ _ (var _ _ _ N) (WordData.add _ _ _ _ _ (var _ _ _ I) (lit_ok s k))) as A.
 unfold Contract.test in A. cbn [eval OPT_MMAP ref lit] in A. rewrite N,I in A. rewrite A in H. injection H as <-.
 cbn [word_cmp]. rewrite word_lo_w2n. unfold plus. destruct (_ <? _);reflexivity.
Qed.
Definition ended k s:=exists w (n:word 64),has ix w s /\ has lim n s /\ w2n n<w2n (plus w k).
Lemma done k d p s t :motion (Plus (W d)) ix p=Some true->
 Completion.run (While (gate k) p) s None t->ended k t.
Proof.
 intros M [E _]. remember (clock s) as n eqn:N. revert s E N.
 induction n as [n IH] using (well_founded_induction N.lt_wf_0).
 intros s E N. rewrite evaluate_unfold in E. cbn [evaluate_body] in E.
 destruct (eval s (gate k)) as [[[z]| | ]|] eqn:V0;try discriminate E.
 destruct (read _ _ _ V0) as (w&v&A&B&C).
 change (W 0) with (n2w 0:word 64) in C.
 destruct (negb (bool_decide (z=n2w 0))) eqn:T.
 2:{ injection E as <-. exists w,v;split;[exact A|split;[exact B|]].
     destruct (w2n v <? w2n (plus w k)) eqn:L;[apply N.ltb_lt,L|discriminate C]. }
 destruct (clock s =? 0) eqn:Z;[discriminate E|].
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,dec_clock s)) as [u h] eqn:G.
 assert (R : Motion.returns u) by (destruct u as [[]|];try exact Logic.I;discriminate E).
 pose proof (proj1 (MotionProof.sound _ _ _ _ M w (dec_clock s) _ _ A G R)) as U.
 subst u. pose proof (evaluate_clock _ _ _ _ G).
 cbn [clock dec_clock set_clock] in *. apply N.eqb_neq in Z.
 exact (IH (clock h) ltac:(lia) h E eq_refl).
Qed.
