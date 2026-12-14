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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord RoundBytes Quote QuoteTail .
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

Definition current m f i:=ptr m ev (exec f) /\ FrameStore.read m (exec f) 32=W i /\ i mod 32=0 /\ i<2^64.
Lemma charge s t f v i off lenval x:proper s->current (image s) f i->has endp x s->
 extent off lenval<=w2n x->run prices s (Some (panSem.Return v)) t->spec i off lenval v.
Proof.
 intros P (M&D&H&U) X B E.
 destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v0&h0&G&_&J&->).
 pose proof (FrameStore.scalar s _ _ _ _ M G) as K. rewrite D in K;subst v0.
 set (s0:=set_var cur (V (W i)) s) in *.
 destruct (Terminal.returned _ _ _ _ _ s0 _ _ P J) as (vs&v1&u&h&R&F&_&J1&->).
 change (Some [V (W i)]=Some vs) in R;injection R as <-.
 pose proof (rounded s0 _ _ _ P F) as A. rewrite RoundBytes.aligned in A by (rewrite natural by lia;exact H);subst v1.
 set (s1:=Meter.later s0 first (V (W i)) u) in *.
 pose proof (from_end _ _ _ _ _ P F) as C.
 assert (Y:has endp x s1) by (apply (CellVars.later s0 u);[discriminate|apply FrameFields.other;[discriminate|exact X]]).
 destruct (Terminal.returned _ _ _ _ _ s1 _ _ C J1) as (vs2&v2&u2&h2&R2&F2&_&J2&->).
 cbn [OPT_MMAP] in R2;rewrite (var _ _ _ Y) in R2;injection R2 as <-.
 pose proof (rounded s1 _ _ _ C F2) as ->.
 set (s2:=Meter.later s1 last (V (round x)) u2) in *.
 destruct (span x) as [R0 Q].
 refine (QuoteTail.calculate s2 h2 v i off lenval (round x) (from_end _ _ _ _ _ C F2) _ (WordData.local _ _ _) H U Q ltac:(lia) J2).
 apply (CellVars.later s1 u2);[discriminate|apply WordData.local].
Qed.
Definition end_value off lenval:=Saturating.clamp (saturated off) (saturated lenval).
Lemma check_ok s t f v i off lenval:proper s->current (image s) f i->has endp (end_value off lenval) s->
 run check s (Some (panSem.Return v)) t->spec i off lenval v.
Proof.
 intros P D X E. unfold end_value in X.
 pose proof (WordData.compare s Equal _ _ _ _ (var _ _ _ X) (lit_ok s ReachGuard.last)) as R.
 rewrite WordData.eqw,Saturating.top,natural in R by (unfold ReachGuard.last;lia).
 destruct (Unpack.separate _ _ _ _ _ E) as [[W0 F]|(u&F&J)];
 pose proof (Unpack.choice _ _ _ _ _ _ _ R F) as Y;destruct (_=?_) eqn:Z.
 - exact (full_ok _ _ _ _ _ _ Y).
 - contradiction (W0 (proj1 (LoopCases.skip _ _ _ Y))).
 - destruct (Unpack.leave _ _ _ _ Y) as (z&_&T&_);discriminate T.
 - apply N.eqb_neq in Z. destruct (LoopCases.skip _ _ _ Y) as [_ ->].
   refine (charge _ _ _ _ _ _ _ _ P D X _ J). unfold extent;rewrite Saturating.top;lia.
Qed.
Lemma known s t f v i off lenval:proper s->current (image s) f i->
 has (strlit "s") (saturated off) s->has (strlit "n") (saturated lenval) s->
 run part s (Some (panSem.Return v)) t->spec i off lenval v.
Proof.
 intros P D A B E.
 destruct (Reservoir.pure _ _ _ _ _ _ _ _ _ _ _ Saturating.added P (var _ _ _ A) (var _ _ _ B) E) as (u&h&C&K&Y&_&F&_).
 exact (check_ok u _ f _ i off lenval C ltac:(rewrite K;exact D) Y F).
Qed.
