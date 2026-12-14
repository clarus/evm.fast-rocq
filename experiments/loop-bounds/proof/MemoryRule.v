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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow Triple HeapRoom ScratchArena HeaderReturn LastDigit NormalBits ShiftMask DivideCode .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord RoundBytes Quote QuoteTail QuoteEnd QuoteRead ChargeGas GradeTable CapacityRaise GradeRules GradeInvoke Expansion .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:words.word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData.
Implicit Types (c d x y:words.word 64).

Import asm panLang WordData FrameFields FrameCall PaintCode PaintLoop.
Implicit Types (base:words.word 64) (width len i j k n:N).
Import CopySlice.
Import CopySlice FrameFields WordData.
Implicit Types (fn:funname) (key:varname) (e:exp 64).
Import SafeCall.
Import FrameCode FrameStore FrameFields FrameChain FrameCall WordData.
Implicit Types (m:World) (f:Pair) (fs:list Pair) (roof:words.word 64).
Import FrameSpace FrameChain FrameFields FrameStore.
Implicit Types (Q:World->list Pair->Prop).
Import MemoryLayout.
Implicit Types (amount expr arg:exp 64).
Import FrameStore FrameFields WordData.
Implicit Types (val resultv:panSem.v 64).
Import SatWord.
Import RoundBytes SatWord WordData.
Implicit Types (off lenval:panSem.v 64).
Import Quote.
Import QuoteTail.
Import QuoteEnd.
Import Grade GradeTable FrameFields FrameStore.
Implicit Types (l:Level).

Definition rules Q:=forall m f fs,chain m f fs->Q m (f::fs)->ready m->
 exists base roof i n,layout m f fs base roof i n /\ i mod 32=0 /\
 w2n (read m (exec f) 64)<ReachGuard.last /\
 (forall k m1,k mod 32=0->ExpandResult.outcome m f base roof i n k m1->Q m1 (f::fs)).
Definition length m a:=w2n (read m a 32).
Definition sized m i:=forall a,ptr m ev a->length m a=i.
Lemma value m f fs base roof i n:chain m f fs->layout m f fs base roof i n->sized m i.
Proof.
 intros [[E _] _] D a A. unfold ptr in E,A;rewrite E in A;injection A as <-.
 unfold length;rewrite (used _ _ _ _ _ _ _ D). apply natural.
 pose proof (length_ok _ _ _ _ _ _ _ D);pose proof (fence _ _ _ _ _ _ _ D);
 pose proof (floor _ _ _ _ _ _ _ D) as U0;unfold PoolRule.limit in U0;lia.
Qed.
Lemma priced Q s off lenval v t f fs:rules Q->proper s->chain (image s) f fs->Q (image s) (f::fs)->ready (image s)->
 from s Quote.total [off;lenval] (Some (panSem.Return v)) t->
 exists i,sized (image s) i /\ Quote.spec i off lenval v.
Proof.
 intros M P C I R F. destruct (M _ _ _ C I R) as (base&roof&i&n&L&H&_).
 exists i;split;[exact (value _ _ _ _ _ _ _ C L)|].
 refine (QuoteRead.cost s _ f _ _ _ _ P _ F). split;[exact (proj1 (proj1 C))|].
 split;[exact (used _ _ _ _ _ _ _ L)|split;[exact H|]].
 pose proof (length_ok _ _ _ _ _ _ _ L);pose proof (fence _ _ _ _ _ _ _ L);
 pose proof (floor _ _ _ _ _ _ _ L) as D;unfold PoolRule.limit in D;lia.
Qed.
Lemma result m m1 f fs base roof i n k:chain m f fs->layout m f fs base roof i n->
 round_ok i k->ExpandResult.outcome m f base roof i n k m1->chain m1 f fs->
 sized m1 (i+k) /\ k mod 32=0.
Proof.
 intros C L H [[-> ->]|(J&B&u&v&_&_&->)] C1.
 - rewrite N.add_0_r;split;[exact (value _ _ _ _ _ _ _ C L)|reflexivity].
 - pose proof (floor _ _ _ _ _ _ _ L) as D;unfold PoolRule.limit in D.
   split;[|unfold round_ok,ReachGuard.last in H;lia].
   intros a A. pose proof (proj1 (proj1 C1)) as E. unfold ptr in E,A;rewrite E in A;injection A as <-.
   unfold length,CoreWrites.change;rewrite FrameStore.same;apply natural;lia.
Qed.
Lemma expansion Q s k v t f fs i :rules Q->proper s->chain (image s) f fs->Q (image s) (f::fs)->
 ready (image s)->sized (image s) i->round_ok i k->k<2^64->
 from s ExpandCode.expand [V (W k)] (Some (panSem.Return v)) t->
 PushWorld.kept_frame (image s) (image t) f fs /\ Q (image t) (f::fs) /\ sized (image t) (i+k).
Proof.
 intros M P C I R D X B F. destruct (M _ _ _ C I R) as (base&roof&j&n&L&_&_&T).
 specialize (D _ (proj1 (proj1 C)));rewrite (value _ _ _ _ _ _ _ C L _ (proj1 (proj1 C))) in D;subst j.
 destruct (ExpandResult.effect _ _ _ _ _ _ _ _ _ _ P C R L F) as (k1&Y&B1&E).
 assert (K:k=k1) by (injection Y as K;change (k mod 2^64=k1 mod 2^64) in K;rewrite !N.mod_small in K by lia;exact K).
 subst k1. pose proof (ExpandResult.after _ _ _ _ _ _ _ _ _ C R L E) as U.
 destruct (result _ _ _ _ _ _ _ _ _ C L X E (proj1 U)) as [Z V0].
 split;[exact U|split;[exact (T k _ V0 E)|exact Z]].
Qed.
