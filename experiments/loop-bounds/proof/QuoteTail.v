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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord RoundBytes Quote .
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

Lemma delta s y x:has upper x s->has lower y s->gives s (diff upper lower) (word_sub x y).
Proof. intros A B;exact (WordData.sub _ _ _ _ _ (var _ _ _ A) (var _ _ _ B)). Qed.
Lemma output s t v i off lenval x y a:
 proper s->has upper x s->has lower y s->has first (W i) s->has last a s->
 i mod 32=0->i<w2n a->(w2n a mod 32=0 \/ w2n a=ReachGuard.last)->
 extent off lenval<=w2n a->run finish s (Some (panSem.Return v)) t->spec i off lenval v.
Proof.
 intros P A B C D H X K L E.
 destruct (Terminal.either s _ full _ _ _ P eq_refl E) as [Y|Y].
 - exact (full_ok _ _ _ _ _ _ Y).
 - pose proof (delta _ _ _ A B) as G.
   pose proof (WordData.sub _ _ _ _ _ (var _ _ _ D) (var _ _ _ C)) as J.
   destruct (Unpack.leave _ _ _ _ Y) as (z&F&Q&_). injection Q as <-.
   unfold gives in G,J;cbn [eval OPT_MMAP] in F;rewrite G in F;unfold diff in F;rewrite J in F;injection F as <-.
   exact (extra _ _ _ _ _ H X K L).
Qed.
Lemma priced s t v i off lenval a:
 proper s->has first (W i) s->has last a s->i mod 32=0->i<w2n a->
 (w2n a mod 32=0 \/ w2n a=ReachGuard.last)->extent off lenval<=w2n a->
 run gas s (Some (panSem.Return v)) t->spec i off lenval v.
Proof.
 intros P A B H X K L E.
 destruct (Terminal.returned _ _ _ _ _ _ _ _ P E) as (vs&v1&u&h&_&F&V0&G&->).
 destruct (SatWord.shape _ V0) as (x&->).
 set (s1:=Meter.later s upper (V x) u) in *.
 pose proof (from_end _ _ _ _ _ P F) as P1.
 destruct (Terminal.returned _ _ _ _ _ s1 _ _ P1 G) as (vs1&v2&u1&h1&_&F1&V1&J&->).
 destruct (SatWord.shape _ V1) as (y&->).
 set (s2:=Meter.later s1 lower (V y) u1) in *.
 refine (output s2 _ _ _ _ _ x y a (from_end _ _ _ _ _ P1 F1) _ (WordData.local _ _ _) _ _ H X K L J).
 - apply (CellVars.later s1 u1);[discriminate|apply WordData.local].
 - apply (CellVars.later s1 u1);[discriminate|apply (CellVars.later s u);[discriminate|exact A]].
 - apply (CellVars.later s1 u1);[discriminate|apply (CellVars.later s u);[discriminate|exact B]].
Qed.
Lemma calculate s t v i off lenval a:
 proper s->has first (W i) s->has last a s->i mod 32=0->i<2^64->
 (w2n a mod 32=0 \/ w2n a=ReachGuard.last)->extent off lenval<=w2n a->
 run compare s (Some (panSem.Return v)) t->spec i off lenval v.
Proof.
 intros P A B H X K L E.
 pose proof (WordData.atleast s _ _ _ _ (var _ _ _ A) (as_n _ _ _ (var _ _ _ B)) X (word_span a)) as R.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W0 F]|(u&F&J)];
 pose proof (Unpack.choice _ _ _ _ _ _ _ R F) as Y;destruct (w2n a<=?i) eqn:Z.
 - apply N.leb_le in Z;exact (flat_ok _ _ _ i off lenval ltac:(right;lia) Y).
 - contradiction (W0 (proj1 (LoopCases.skip _ _ _ Y))).
 - destruct (Unpack.leave _ _ _ _ Y) as (z&_&T&_);discriminate T.
 - apply N.leb_gt in Z. destruct (LoopCases.skip _ _ _ Y) as [_ ->].
   exact (priced _ _ _ _ _ _ _ P A B H Z K L J).
Qed.
