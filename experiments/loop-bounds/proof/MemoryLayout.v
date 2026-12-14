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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow Triple HeapRoom ScratchArena HeaderReturn LastDigit .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace .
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

Import asm panLang WordData FrameFields FrameCall PaintCode PaintLoop.
Implicit Types (base:word 64) (width len i j k n:N).
Import CopySlice.
Import CopySlice FrameFields WordData.
Implicit Types (fn:funname) (key:varname) (e:exp 64).
Import SafeCall.
Import FrameCode FrameStore FrameFields FrameChain FrameCall WordData.
Implicit Types (m:World) (f:Pair) (fs:list Pair) (roof:word 64).
Import FrameSpace FrameChain FrameFields FrameStore.
Implicit Types (Q:World->list Pair->Prop).

Definition width0 base roof:=w2n roof-w2n base.
Record layout m f fs base roof i n:Prop:={
 address: read m (exec f) 24=base;
 used: read m (exec f) 32=W i;
 capacity: read m (exec f) 40=W n;
 length_ok:i<=n;
 top_ok:ptr m FrameSpace.top roof;
 end_ok:ptr m arena (plus base n);
 fence:w2n base+n<=w2n roof;
 floor:w2n roof<=PoolRule.limit;
 aligned:w2n base mod 8=0;
 outside:PushCode.excludes (f::fs) base (width0 base roof)
}.
Lemma within m f fs base roof i n j k:layout m f fs base roof i n->
 w2n base+j+k<=w2n roof->in_bounds base (width0 base roof) (plus base j) k.
Proof.
 intros L H. pose proof (floor _ _ _ _ _ _ _ L) as D. unfold PoolRule.limit in D.
 pose proof (aligned _ _ _ _ _ _ _ L) as A. unfold in_bounds,PaintWord.part,Buffer.area,width0.
 rewrite Cyclic.small_add by lia;repeat split;try assumption;lia.
Qed.
Lemma raised m f fs base roof i n x:layout m f fs base roof i n->
 w2n (plus base n)+w2n (word_sub x (W n))<=w2n roof->
 n+w2n (word_sub x (W n))=w2n x /\ w2n base+w2n x<=w2n roof.
Proof.
 intros L H. pose proof (floor _ _ _ _ _ _ _ L) as D. unfold PoolRule.limit in D.
 pose proof (fence _ _ _ _ _ _ _ L) as B. rewrite Cyclic.small_add in H by lia.
 assert (G:plus (W n) (w2n (word_sub x (W n)))=x) by (unfold plus;rewrite id_n;apply WORD_SUB_ADD2).
 assert (K:w2n (W n)=n) by (apply natural;lia).
 apply (f_equal w2n) in G. rewrite Cyclic.small_add in G by lia. lia.
Qed.
Definition protected m m1 := forall key,key<>arena->forall a,ptr m key a->ptr m1 key a.
Lemma from_reserve m m1 a :FrameFields.reg m1=FrameFields.reg (reserve m a)->protected m m1.
Proof.
 unfold protected,ptr;intros E key H w P.
 rewrite E;cbn [reserve FrameFields.reg]. rewrite FLOOKUP_UPDATE. destruct (decide _);congruence.
Qed.
Lemma guarded m m1 f fs : chain m f fs->ready m->protected m m1->
 FrameCongruence.preserved m m1 (f::fs)->PushWorld.kept_frame m m1 f fs.
Proof.
 intros C R K H. pose proof (proj1 C) as F. destruct C as [[E G] [D [L [x X]]]].
 assert (Y:current m1 f) by (split;apply K;[discriminate|exact E|discriminate|exact G]).
 split.
 - split;[exact Y|split;[exact D|]]. split.
   + exact (FrameCongruence.retain _ _ _ _ (FrameCongruence.link_eq _ _ _ _ H) (FrameCongruence.shrink _ _ _ _ H) L).
   + exists x;apply K;[discriminate|exact X].
 - split;[|exact (FrameCongruence.saved _ _ _ H)].
   apply (proj2 (on _ _ Y));unfold FrameChain.awake.
   rewrite (FrameCongruence.ck _ _ _ _ 32 H),(FrameCongruence.ex _ _ _ _ 104 H) by lia.
   exact (proj1 (on _ _ F) R).
Qed.
Definition region base roof m m1 := Buffer.limited base (width0 base roof) (mem m) (mem m1).
Definition fixed m base roof m1:=FrameFields.reg m1=FrameFields.reg m /\ region base roof m m1.
Lemma kept m m1 f fs base roof:chain m f fs->ready m->PushCode.excludes (f::fs) base (width0 base roof)->
 fixed m base roof m1->PushWorld.kept_frame m m1 f fs.
Proof.
 intros A B C [G R]. exact (guarded _ _ _ _ A B ltac:(unfold protected,ptr;rewrite G;auto)
   (PushWorld.protect m m1 _ _ _ C R)).
Qed.
