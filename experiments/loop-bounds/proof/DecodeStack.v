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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice HeaderReturn HeapRoom HeapAddress LastDigit Triple.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk Slices Uncompact ResolveStep.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData.
Implicit Types (c d x y:word 64).
Implicit Types (m n:StoreMap).
Import FrameFields WordData.
Implicit Types (e:exp 64) (i j k:N).
Import FrameFields Completion Unpack WordData.
Implicit Types (key otherkey:varname) (stk l:list (word 64)) (fuel:nat).
Import Spine.
Import SpineAlloc.
Import SpineWrite.
Implicit Types (ks:list varname) (strict:bool).
Import SpineStep.
Import SpineFlow.
Import SpinePush.
Import SpineLoop.
Import SpineBound.
Import TrieSilence.
Import FrameFields Completion Unpack WordData Spine.
Implicit Types (g worldB:World) (f:funname) (R:WorldFlow.relation).
Import Borrow Spine SpineWrite.
Import Borrow Spine SpineWrite WordData.
Import BorrowWrite Borrow.
Import BorrowPush.
Import BorrowStep.
Import BorrowLoop.
Import BorrowMark.
Import Borrow FrameFields Completion Unpack WordData Spine SpineWrite.
Implicit Types (len low off:N).
Import Partition.
Import Partition.
Implicit Types (keys:list varname).
Import Partition LowerWrite.
Import Partition.
Import Terminal.
Import Parsing.
Import ArrayWalk.
Implicit Types (cost bound height:N).

Definition tag m a i := m (plus a 8)=Word (W i).
Inductive headroom m a : N->Prop :=
 | extension : tag m a 1->headroom m a 3
 | branch b i : tag m a 2->m (plus a 16)=Word b->fits b 176->
   m (plus a 32)=Word (W i)->i<16->headroom m a (3*(16-i)).
Inductive trail m : N->word 64->N->Prop :=
 | bottom low : trail m low (W 0) 0
 | next low a b cost height : low<=w2n a->mapped a->m a=Word b->headroom m a cost->
   trail m (w2n a+88) b height->trail m low a (cost+height).
Definition pile s a height := trail (memory s) 0 a height /\ (a=W 0 \/ old s a).
Definition raised s t a := Fence.scratch 88 s a t /\ exists cost,headroom (memory t) a cost.
Definition pair a b := panSem.RStruct [V a;V b].
Definition decoded s v t :=
 (exists a,v=pair (W 0) a /\ fits a 32 /\ stable s t) \/
 (exists a,v=pair (W 1) a /\ (mapped a->raised s t a)).
Lemma headcost m a cost : headroom m a cost->3<=cost<=48.
Proof. intro H;destruct H;lia. Qed.
Lemma add a i : mapped a->i<88->w2n (plus a i)=w2n a+i.
Proof. intros H X;apply Cyclic.small_add;unfold mapped,Mapped.hi in H;lia. Qed.
Lemma different a i j : mapped a->i<88->j<88->i<>j->plus a i<>plus a j.
Proof. intros M I J K E;apply (f_equal (@w2n 64)) in E;rewrite (add _ _ M I),(add _ _ M J) in E;lia. Qed.
Lemma copied m n a cost :
 (forall i,i=8 \/ i=16 \/ i=32 -> n (plus a i)=m (plus a i))->
 headroom m a cost->headroom n a cost.
Proof.
 intros M H;destruct H as [T|b i T B R X I];unfold tag in *.
 - constructor. unfold tag. rewrite M;auto.
 - eapply branch with (b:=b);unfold tag;try rewrite M;auto.
Qed.
Lemma raised_head m n a cost : mapped a->
 (forall w,w2n a<=w2n w->n w=m w)->headroom m a cost->headroom n a cost.
Proof.
 intros M H;apply copied. intros i I;apply H. rewrite (add a i M ltac:(lia));lia.
Qed.
Lemma preserve m bound a cost : trail m bound a cost ->
 forall n low, (a=W 0 \/ low<=w2n a) ->
 (forall w,w2n a<=w2n w->n w=m w)->trail n low a cost.
Proof.
 intros H. induction H as [bound|bound a b cost height L M A B T IH];intros n low D K;[constructor|].
 assert (Y:low<=w2n a).
 { destruct D as [->|];[unfold mapped,lo in M;rewrite natural in M by lia;lia|assumption]. }
 eapply next;[exact Y|exact M|rewrite K by lia;exact A|exact (raised_head _ _ _ _ M K B)|].
 inversion T;subst;[constructor|]. apply IH;[right;assumption|intros;apply K;lia].
Qed.
Lemma old_upper s a b : old s a->w2n a<=w2n b->old s b.
Proof.
 intros [X [g [C J]]] I. split;[lia|exists g;split;[exact C|lia]].
Qed.
Lemma move s t a cost : stable s t->pile s a cost->pile t a cost.
Proof.
 intros [_ [S E]] [T [->|D]].
 - inversion T;subst;[split;[constructor|auto]|].
   match goal with M:mapped (W 0) |- _=>unfold mapped,lo in M;rewrite natural in M by lia;lia end.
 - split;[eapply preserve;[exact T|right;lia|intros w X;apply E;exact (old_upper _ _ _ D X)]|
     right;exact (old_kept _ _ _ S D)].
Qed.
Lemma before s t v u :stable s t->decoded t v u->decoded s v u.
Proof.
 intros R [(a&->&A&B)|(a&->&M)].
 - left;exists a;split;[reflexivity|split;[exact A|exact (Partition.chain _ _ _ R B)]].
 - right;exists a;split;[reflexivity|intro K].
   destruct (M K) as [[P [X [Y [[g [G L]] E]]]] H]. split;[|assumption].
   split;[exact P|split;[exact X|split;[exact Y|split]]].
   + exists g;split;[unfold cursor in G;rewrite (proj1 (proj2 R)) in G;assumption|exact L].
   + intros w W0. rewrite (E _ (old_kept _ _ _ (proj1 (proj2 R)) W0));exact (proj2 (proj2 R) _ W0).
Qed.
