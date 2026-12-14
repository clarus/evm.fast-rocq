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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld .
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

Definition next a n:=HeapRoom.rounded a (W n).
Definition arena:=PoolRule.frame.
Definition top:=PoolRule.arena.
Definition reserve m a :=world (FrameFields.reg m |+ (arena,V a)) (mem m).
Lemma opening s e (arg:exp 64) xs p a b v t : proper s->gives s e a->gives s arg b->
 run (PoolGate.gate e arg xs p) s (Some (panSem.Return v)) t->w2n b<=w2n a /\ run p s (Some (panSem.Return v)) t.
Proof.
 intros C A B E. pose proof (WordData.compare s Lower _ _ _ _ A B) as K. cbn [word_cmp] in K;rewrite word_lo_w2n in K.
 pose proof (Trap.guarded _ _ _ _ _ _ C E Logic.I) as R. split;[|exact R].
 destruct (Unpack.separate _ _ _ _ _ E) as [[W H]|(u&H&G)];
 pose proof (Unpack.choice _ _ _ _ _ _ _ K H) as V0;destruct (w2n a<?w2n b) eqn:T;
 try solve [exfalso;exact (Trap.trapped s _ _ _ C V0 Logic.I)|apply N.ltb_ge;assumption].
Qed.
Definition alloc:=strlit "frame_mem_alloc".
Lemma allocated s a roof n v t:proper s->ptr (image s) arena a->ptr (image s) top roof->w2n a<=w2n roof->n<2^64->
 from s alloc [V (W n)] (Some (panSem.Return v)) t->
 w2n a+n<=w2n roof /\ image t=reserve (image s) (next a n).
Proof.
 intros C A B H K (p&l&ret0&L&E&T). unfold lookup_code,alloc in L;rewrite PoolStart.code_frame_mem_alloc in L.
 cbn [binding guestFn_frame_mem_alloc] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as P I R;subst p l ret0.
 match type of E with run _ ?u _ _=>set (m0:=u) in * end.
 change (run (PoolGate.grow arena (Var Global top) [lit 6] [lit 6]) m0 (Some (panSem.Return v)) t) in E.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (A:gives m0 (Var Global arena) a) E) as (u&G&->).
 set (g:=set_var PoolGate.old (V a) m0) in *.
 assert (Y:has PoolGate.old a g) by apply WordData.local.
 assert (N0:has PoolGate.size (W n) g) by (apply FrameFields.other;[discriminate|reflexivity]).
 destruct (opening g _ (ref PoolGate.size) [lit 6] _ _ _ _ _ C
  (WordData.sub _ _ _ _ _ (B:gives g (Var Global top) roof) (var _ _ _ Y)) N0 G) as [Z O].
 pose proof (PoolGrow.ordered a roof (W n) H Z) as D. rewrite natural in D by lia.
 split;[exact D|].
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (HeapRoom.expression g a (W n) Y N0) O) as (h&J&->).
 set (g1:=set_var PoolGate.fresh (V (next a n)) g) in *.
 pose proof (Trap.guarded _ _ _ g1 _ _ C J Logic.I) as F.
 assert (M:gives g1 (ref PoolGate.fresh) (next a n)) by (apply var,WordData.local).
 destruct (LoopCases.seq _ _ _ _ _ (fun z0 u0 L=>proj1 (Scratch.place g1 _ _ arena _ _ M L)) F) as (u0&S&V0).
 destruct (Scratch.place g1 _ _ arena _ _ M S) as [_ ->].
 destruct (Unpack.leave _ _ _ _ V0) as (x&_&_&->). reflexivity.
Qed.
