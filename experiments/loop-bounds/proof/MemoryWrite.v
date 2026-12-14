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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord RoundBytes Quote QuoteTail QuoteEnd QuoteRead ChargeGas GradeTable CapacityRaise GradeRules GradeInvoke Expansion MemoryRule MemoryDebit MemoryBill SatBill LoadTemp StackMap ExpChecked BasicGas GradeCheck IssueCharge Store256 StoreBytes SwapRule .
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
Import MemoryRule.
Import MemoryDebit.
Implicit Types (budget:N).
Import MemoryBill.
Import SatBill.
Import IssueCharge FrameStore FrameFields.

Definition permission Q:=forall m f fs base roof i n,chain m f fs->Q m (f::fs)->ready m->
 layout m f fs base roof i n->forall m1,FrameFields.reg m1=FrameFields.reg m->
 Buffer.limited base i (mem m) (mem m1)->Q m1 (f::fs).
Definition guard Q:=StackMap.stack_guard Q /\ MemoryRule.rules Q /\ permission Q.
Lemma area m f fs base roof i n:layout m f fs base roof i n->
 Buffer.area base i /\ PushCode.excludes (f::fs) base i /\ i+32<2^64.
Proof.
 intros L. pose proof (MemoryLayout.length_ok _ _ _ _ _ _ _ L) as J.
 pose proof (MemoryLayout.fence _ _ _ _ _ _ _ L) as X.
 pose proof (MemoryLayout.floor _ _ _ _ _ _ _ L) as D;unfold PoolRule.limit in D.
 split;[split;[lia|exact (MemoryLayout.aligned _ _ _ _ _ _ _ L)]|split;[|lia]].
 intros g A w B H. apply (MemoryLayout.outside _ _ _ _ _ _ _ L g A w B). unfold Buffer.within,width0 in *;lia.
Qed.
Lemma after Q m m1 f fs base roof i n budget:permission Q->chain m f fs->Q m (f::fs)->ready m->
 layout m f fs base roof i n->FrameChain.total m (f::fs)<budget->
 FrameFields.reg m1=FrameFields.reg m->Buffer.limited base i (mem m) (mem m1)->
 has_level (with_guard Q) Charged budget m1.
Proof.
 intros U C I R L K G H. destruct (area _ _ _ _ _ _ _ L) as [_ [Z _]].
 destruct (PushWorld.guarded m m1 _ _ C R ltac:(unfold PushWorld.same_key,ptr;rewrite G;auto)
  (PushWorld.protect m m1 _ _ _ Z H)) as (C1&R1&V0).
 exists (FrameChain.total m1 (f::fs));split;[|split;[lia|exact R1]].
 exists f,fs;split;[exact C1|split;[exact (U _ _ _ _ _ _ _ C I R L _ G H)|reflexivity]].
Qed.
Definition pos key:=Op Add [FrameCode.field ev 24;ref key].
Lemma location s f base key w v:ptr (image s) ev (exec f)->read (image s) (exec f) 24=base->
 has key w s->eval s (pos key)=Some v->v=V (word_add base w).
Proof.
 intros P A B E. destruct (FrameStore.sum _ _ _ _ E) as (x&y&H&X&->).
 pose proof (FrameStore.scalar s _ _ _ _ P H) as K. rewrite A in K;injection K as ->.
 unfold gives in X;rewrite (var _ _ _ B) in X;injection X as <-;reflexivity.
Qed.
Lemma bound m f fs base roof i n off lenval k:chain m f fs->layout m f fs base roof i n->
 held m off lenval->saturated lenval=W k->0<k->k<2^64->
 PaintWord.part base i (word_add base (saturated off)) k.
Proof.
 intros C L H X B K. specialize (H _ (proj1 (proj1 C))).
 rewrite (MemoryRule.value _ _ _ _ _ _ _ C L _ (proj1 (proj1 C))) in H.
 unfold cover,extent in H. rewrite X in H. destruct H as [T|T].
 - apply (f_equal w2n) in T;rewrite !natural in T by lia;lia.
 - rewrite natural in T by lia.
   pose proof (proj1 (area _ _ _ _ _ _ _ L)) as Y.
   split;[exact Y|]. destruct Y as [U _].
   replace (word_add base (saturated off)) with (plus base (w2n (saturated off))) by (unfold plus;rewrite id_n;reflexivity).
   rewrite Cyclic.small_add by lia;lia.
Qed.
Lemma paid Q s budget off lenval key p r t:proper s->Trap.relevant r->
 CellVars.data s QuoteRead.src off->MemoryBill.paid Q Charged budget off lenval (image s)->
 run (DecCall key One SatWord.sat [ref QuoteRead.src] p) s r t->
 exists u h,proper u /\ has key (saturated off) u /\ MemoryBill.paid Q Charged budget off lenval (image u) /\
 run p u r h /\ image t=image h.
Proof.
 intros P T X I E. destruct (exposed _ _ _ _ _ _ _ _ (SafeCall.known SatWord.sat eq_refl) P T E) as (vs&v&u&h&F&G&_&Y&->).
 cbn [OPT_MMAP] in F;rewrite (CellVars.field _ _ _ X) in F;injection F as <-.
 pose proof (SatWord.computed _ _ _ _ G) as ->.
 pose proof (SafeCall.silent SatWord.sat _ _ _ _ eq_refl P G) as Z.
 exists (Meter.later s key (V (saturated off)) u),h. split;[exact (from_end _ _ _ _ _ P G)|].
 split;[apply WordData.local|split;[change (MemoryBill.paid Q Charged budget off lenval (image u));rewrite <-Z;exact I|auto]].
Qed.
