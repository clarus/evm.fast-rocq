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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandCode CapacityStep CapacityRaise .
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
Import CapacityStep ExpandCode.
Import CapacityRaise.

Definition result m f base roof i n k m2 :=
 let j:=wanted n (i+k) in
 i+k<=j /\ w2n base+j<=w2n roof /\
 exists (u v:World),complete m f base roof n j u /\ fixed u base roof v /\
 m2=CoreWrites.change v f 32 (W (i+k)).
Lemma unchanged m m2 f fs base roof i n k:chain m f fs->ready m->layout m f fs base roof i n->
 result m f base roof i n k m2->PushWorld.kept_frame m m2 f fs.
Proof.
 intros C R L (_&_&u&v&H&T&->).
 destruct (CapacityStep.unchanged _ _ _ _ _ _ _ _ _ C R L H) as [A _].
 pose proof (MemoryLayout.kept _ _ _ _ _ _ (proj1 A) (proj1 (proj2 A)) (outside _ _ _ _ _ _ _ L) T) as D.
 refine (PushWorld.trans _ _ _ _ _ (PushWorld.trans _ _ _ _ _ A D) _).
 exact (PushWorld.ordinary _ _ _ 32 (W (i+k)) (proj1 D) (proj1 (proj2 D)) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Lemma finished m s t f fs base roof i n k v:proper s->chain m f fs->ready m->layout m f fs base roof i n->
 k<2^64->has lenkey (W i) s->has ExpandCode.add (W k) s->has nlen (W (i+k)) s->
 complete m f base roof n (CapacityRaise.actual n (W (i+k))) (image s)->
 run ExpandCode.finish s (Some (panSem.Return v)) t->result m f base roof i n k (image t).
Proof.
 intros C P R L K A B X H E. destruct (CapacityStep.unchanged _ _ _ _ _ _ _ _ _ P R L H) as [[Y _] Z].
 destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (h&G&J).
 destruct (ExpandCode.call s lenkey _ _ _ _ _ C (proj1 (proj1 Y)) A (var _ _ _ B) G) as (u&w&F&->).
 rewrite Z in F.
 pose proof (floor _ _ _ _ _ _ _ L) as D. unfold PoolRule.limit in D.
 pose proof (fence _ _ _ _ _ _ _ L) as U. pose proof (length_ok _ _ _ _ _ _ _ L) as I.
 assert (T:w2n (plus base i)<2^40) by (rewrite Cyclic.small_add;lia).
 pose proof (MemorySpan.limited _ _ _ _ _ C T K F) as N0. unfold MemorySpan.upper,Mapped.hi in N0.
 destruct (CapacityRaise.size n (i+k) ltac:(lia) ltac:(lia)) as [S V0]. rewrite S in H.
 assert (W0:w2n base+wanted n (i+k)<=w2n roof).
 { destruct H as [[A0 _]|(_&A0&_)];[rewrite A0;exact U|exact A0]. }
 destruct (CopySlice.inside _ _ _ _ _ _ _ (MemoryLayout.within _ _ _ _ _ _ _ i k L ltac:(lia)) F) as [_ [U1 [_ W1]]].
 set (s0:=set_locals (locals s) u) in *.
 assert (A2:ptr (image s0) ev (exec f)).
 { unfold ptr;change (FLOOKUP (globals u) ev=Some (V (exec f)));rewrite U1;exact (proj1 (proj1 Y)). }
 assert (X2:has nlen (W (i+k)) s0) by exact X.
 destruct (FrameStore.saved _ _ _ _ _ _ _ _ _ A2 (var _ _ _ X2) J) as (h1&M&_&O).
 destruct (Unpack.leave _ _ _ _ O) as (w0&_&_&->).
 split;[exact V0|split;[exact W0|]]. exists (image s),(image u).
 split;[exact H|split;[split;assumption|exact M]].
Qed.
Lemma work s t f fs base roof i n k v:proper s->chain (image s) f fs->ready (image s)->
 layout (image s) f fs base roof i n->k<2^64->has lenkey (W i) s->has ExpandCode.add (W k) s->
 has nlen (W (i+k)) s->has cap (W n) s->
 run (Seq guard ExpandCode.finish) s (Some (panSem.Return v)) t->result (image s) f base roof i n k (image t).
Proof.
 intros C P R L K A B X Y E. destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (u&G&J).
 pose proof (CapacityRaise.step _ _ _ _ _ _ _ _ _ C (proj1 (proj1 P)) L Y X G) as M.
 refine (finished _ _ _ _ _ _ _ _ _ _ _ (outcome_ok _ _ _ _ C G) P R L K _ _ _ M J).
 - exact (proj2 (MotionProof.sound unitUp lenkey guard false eq_refl _ _ _ _ A (proj1 G) Logic.I)).
 - exact (proj2 (MotionProof.sound unitUp ExpandCode.add guard false eq_refl _ _ _ _ B (proj1 G) Logic.I)).
 - exact (proj2 (MotionProof.sound unitUp nlen guard false eq_refl _ _ _ _ X (proj1 G) Logic.I)).
Qed.
