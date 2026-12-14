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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandCode .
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
Import MemoryLayout.
Implicit Types (amount expr arg:exp 64).
Import ExpandCode.

Definition installed_cap m f base roof n j m2 := exists m1,
 FrameFields.reg m1=FrameFields.reg (reserve m (next (plus base n) (j-n))) /\
 region base roof m m1 /\ m2=CoreWrites.change m1 f 40 (W j).
Definition complete m f base roof n j m2 :=
 (j=n /\ m2=m) \/ (n<=j /\ w2n base+j<=w2n roof /\ installed_cap m f base roof n j m2).
Lemma unchanged m m2 f fs base roof i n j:chain m f fs->ready m->layout m f fs base roof i n->
 complete m f base roof n j m2->
 PushWorld.kept_frame m m2 f fs /\ FrameStore.read m2 (exec f) 24=base.
Proof.
 intros C R L [(->&->)|(_&_&m1&G&H&->)].
 - split;[unfold PushWorld.kept_frame;auto|exact (address _ _ _ _ _ _ _ L)].
 - pose proof (PushWorld.protect m m1 _ _ _ (outside _ _ _ _ _ _ _ L) H) as V0.
   pose proof (MemoryLayout.guarded _ _ _ _ C R (from_reserve _ _ _ G) V0) as T.
   split.
   + exact (PushWorld.trans _ _ _ _ _ T (PushWorld.ordinary _ _ _ 40 (W j) (proj1 T) (proj1 (proj2 T))
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
   + unfold CoreWrites.change. rewrite FrameStore.elsewhere by lia.
     rewrite (FrameCongruence.ex _ _ _ _ _ V0) by lia. exact (address _ _ _ _ _ _ _ L).
Qed.
Lemma after s t f fs base roof i n x:proper s->ptr (image s) ev (exec f)->
 layout (image s) f fs base roof i n->has cap (W n) s->has ncap x s->
 run ExpandCode.after s None t->complete (image s) f base roof n (w2n x) (image t) /\ locals t=locals s.
Proof.
 intros C A L H X E. destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (u&B&D).
 destruct (reserve_ok _ _ _ _ _ _ _ _ _ C L H X B) as (J&K&G&Y).
 pose proof (outcome_ok _ _ _ _ C B) as C1.
 destruct (LowerWrite.after _ _ _ _ _ D eq_refl Logic.I) as (u1&F&N0).
 assert (A1:ptr (image u) ev (exec f)).
 { apply (from_reserve (image s) (image u) _ (f_equal FrameFields.reg G));[discriminate|exact A]. }
 assert (H1:has cap (W n) u) by (unfold has;rewrite Y;exact H).
 assert (X1:has ncap x u) by (unfold has;rewrite Y;exact X).
 pose proof (WordData.sub _ _ _ _ _ (var _ _ _ X1) (var _ _ _ H1)) as T.
 destruct (ExpandCode.call _ _ _ _ _ _ _ C1 A1 H1 T F) as (h&v&M&->).
 assert (Z:FrameStore.read (image u) (exec f) 24=base) by (rewrite G;exact (address _ _ _ _ _ _ _ L)).
 rewrite Z,<- (id_n (word_sub x (W n))) in M.
 destruct (CopySlice.inside _ _ _ _ _ _ _ (MemoryLayout.within _ _ _ _ _ _ _ n (w2n (word_sub x (W n))) L ltac:(lia)) M) as [_ [U [_ W0]]].
 set (h1:=set_locals (locals u) h) in *.
 assert (A2:ptr (image h1) ev (exec f)).
 { unfold ptr;change (FLOOKUP (globals h) ev=Some (V (exec f)));rewrite U;exact A1. }
 assert (X2:has ncap x h1) by exact X1.
 destruct (FrameStore.stored h1 ev 40 _ _ _ _ _ A2 (var _ _ _ X2) N0) as [_ [S R]].
 split;[|rewrite R;exact Y]. right;split;[lia|split;[exact K|]].
 exists (image h1);split.
 - replace (w2n x-n) with (w2n (word_sub x (W n))) by lia.
   rewrite <- G;exact U.
 - split;[|unfold CoreWrites.change;rewrite id_n;exact S].
   change (region base roof (image u) (image h)) in W0.
   rewrite G in W0;exact W0.
Qed.
