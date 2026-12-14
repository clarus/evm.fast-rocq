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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances LastDigit ScratchArena BlockCode.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas PaintEffect Buffer Quartet StoreFour Trap Scratch PushCode PushWorld PushMove PushAlloc.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
From Galette.HOL.src.combin Require Import combin.
Import WordData.
Import FrameStore.
Import FrameRefill.
Import FrameException.
Import FrameChain.
Implicit Types (f g:Pair) (fs gs:list Pair).
Import FrameCongruence.
Import FrameCode FrameStore FrameFields FrameRefill FrameChain FrameCall Grade GradeTable.
Implicit Types (l:Level) (k n:N).
Import ChargeGas.
Implicit Types (Q:World->list Pair->Prop).
Import CoreWrites.
Import FrameLocal.
From Candidate Require Import InputGuard.
Import FrameCode FrameStore FrameFields FrameChain FrameLocal WordData.
Implicit Types (i j:N).
Import Trap.
Import PushCode.

Import PushWorld.
Import PushAlloc.

Lemma clamp_effect s i n v r t : n<1024 ->has ncap (W (n*2)) s->own s i v ->
 run clamp s r t ->r=None /\ image t=image s /\ proper s=proper t /\
 has ncap (W (widened n)) t /\ own t i v.
Proof.
 intros A B H E. pose proof (WordData.lower s _ _ 1024 (n*2) (lit_ok s 1024) (var _ _ _ B) ltac:(lia) ltac:(lia)) as K.
 pose proof (Unpack.choice _ _ _ _ _ _ _ K E) as D. destruct (1024<?n*2) eqn:F.
 - apply N.ltb_lt in F. destruct (LoopCases.set _ _ _ _ _ _ (lit_ok s 1024) D) as [-> ->].
   unfold widened. rewrite N.min_r by lia. split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
   split;[apply WordData.local|apply PushAlloc.set;[discriminate|discriminate|exact H]].
 - apply N.ltb_ge in F. destruct (LoopCases.skip _ _ _ D) as [-> ->].
   unfold widened;rewrite N.min_l by lia;auto.
Qed.
Lemma widen s f fs i n v r t : proper s->ptr (image s) ev (exec f)->
 layout (image s) f fs i n->own s i v->i=n->n<1024->has cap (W n) s->
 run (Dec ncap One (times cap 2) (Seq clamp alloc_stack)) s r t->relevant r->outcome s f i n v r t.
Proof.
 intros C P L S I N0 A E R.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (LastDigit.mul _ _ _ 2 (var _ _ _ A)) E) as (h&B&->).
 set (s0:=set_var ncap (V (W (n*2))) s) in *.
 assert (O:own s0 i v) by (apply PushAlloc.set;[discriminate|discriminate|exact S]).
 assert (K:has ncap (W (n*2)) s0) by apply WordData.local.
 destruct (LoopCases.seq _ _ _ _ _ (fun z u D=>proj1 (clamp_effect _ _ _ _ _ _ N0 K O D)) B) as (u&D&F).
 destruct (clamp_effect _ _ _ _ _ _ N0 K O D) as [_ [M [Y [X J]]]].
 change (image u=image s) in M. change (proper s=proper u) in Y.
 assert (T:ptr (image u) ev (exec f)) by (rewrite M;exact P).
 assert (U:layout (image u) f fs i n) by (rewrite M;exact L).
 rewrite Y in C.
 destruct (PushAlloc.alloc _ _ _ _ _ _ _ _ C T U J I N0 X F R) as [-> [W0 [j H]]].
 split;[reflexivity|split;[apply end_scope;[discriminate|discriminate|exact W0]|]].
 rewrite M in H. exists j;exact H.
Qed.
Definition expanded s f i n v r t := stuck (image s) r (image t) \/ outcome s f i n v r t.
Lemma grow_effect s f fs i n v r t : proper s->ptr (image s) ev (exec f)->
 layout (image s) f fs i n->own s i v->i=n->has cap (W n) s->
 run grow s r t->relevant r->expanded s f i n v r t.
Proof.
 intros C P L S I A E R. pose proof (proj1 (proj2 L)) as N0.
 pose proof (atleast s _ _ n 1024 (var _ _ _ A) (lit_ok _ 1024) ltac:(lia) ltac:(lia)) as K.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W B]|(h&B&F)];
 pose proof (Unpack.choice _ _ _ _ _ _ _ K B) as D;destruct (1024<=?n) eqn:H.
 - destruct (GradeRules.raised _ _ _ _ _ D) as (val&->&->). left;exists val;split;reflexivity.
 - contradiction (W (proj1 (LoopCases.skip _ _ _ D))).
 - destruct (GradeRules.raised _ _ _ _ _ D) as (val&Y&_);discriminate.
 - apply N.leb_gt in H. destruct (LoopCases.skip _ _ _ D) as [_ ->].
   right;exact (widen _ _ _ _ _ _ _ _ C P L S I H A F R).
Qed.
Lemma expand_effect s f fs i n v r t : proper s->ptr (image s) ev (exec f)->
 layout (image s) f fs i n->own s i v->has cap (W n) s->
 run expand s r t->relevant r->expanded s f i n v r t.
Proof.
 intros C P L S A E R. pose proof (proj1 (proj2 L)) as N0. pose proof (proj1 L) as J.
 pose proof (atleast s _ _ i n (var _ _ _ (proj1 S)) (var _ _ _ A) ltac:(lia) ltac:(lia)) as K.
 pose proof (Unpack.choice _ _ _ _ _ _ _ K E) as D. destruct (n<=?i) eqn:H.
 - apply N.leb_le in H. exact (grow_effect _ _ _ _ _ _ _ _ C P L S ltac:(lia) A D R).
 - apply N.leb_gt in H. destruct (LoopCases.skip _ _ _ D) as [-> ->].
   right;split;[reflexivity|split;[exact S|exists n;constructor;exact H]].
Qed.
