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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandCode CapacityStep .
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

Definition pick n x:=if n*2<?w2n x then plus x 1024 else W (n*2).
Definition actual n x:=if n<?w2n x then w2n (pick n x) else n.
Definition wanted n j:=if n<?j then (if n*2<?j then j+1024 else n*2) else n.
Lemma clamped s t n x :n*2<2^64->has ncap (W (n*2)) s->has nlen x s->run clamp s None t->
 image t=image s /\ has ncap (pick n x) t.
Proof.
 intros D A X E. pose proof (WordData.lower s _ _ (n*2) (w2n x) (var _ _ _ A) (as_n _ _ _ (var _ _ _ X)) D (word_span x)) as K.
 pose proof (Unpack.choice _ _ _ _ _ _ _ K E) as H. unfold pick. destruct (n*2<?w2n x).
 - destruct (LoopCases.set _ _ _ _ _ _ (WordData.add _ _ _ _ _ (var _ _ _ X) (lit_ok s 1024)) H) as [_ ->].
   split;[reflexivity|apply WordData.local].
 - destruct (LoopCases.skip _ _ _ H) as [_ ->];auto.
Qed.
Lemma raised s t f fs base roof i n x:proper s->ptr (image s) ev (exec f)->
 layout (image s) f fs base roof i n->has cap (W n) s->has nlen x s->
 run grow s None t->complete (image s) f base roof n (w2n (pick n x)) (image t).
Proof.
 intros C A L H X E. pose proof (floor _ _ _ _ _ _ _ L) as D. unfold PoolRule.limit in D.
 pose proof (fence _ _ _ _ _ _ _ L) as B.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (LastDigit.mul _ _ _ 2 (var _ _ _ H)) E) as (h&G&->).
 set (g:=set_var ncap (V (W (n*2))) s) in *.
 assert (T:has cap (W n) g) by (apply FrameFields.other;[discriminate|assumption]).
 assert (Y:has nlen x g) by (apply FrameFields.other;[discriminate|assumption]).
 destruct (LowerWrite.after _ _ _ _ _ G eq_refl Logic.I) as (u&F&J).
 destruct (clamped g u n x ltac:(lia) (WordData.local _ _ _) Y F) as [R K].
 change (image u=image s) in R.
 assert (P:has cap (W n) u).
 { exact (proj2 (MotionProof.sound unitUp cap clamp false eq_refl _ _ _ _ T (proj1 F) Logic.I)). }
 change (complete (image s) f base roof n (w2n (pick n x)) (image h)). rewrite <-R.
 exact (proj1 (CapacityStep.after _ _ _ _ _ _ _ _ _ (outcome_ok _ g _ _ C F)
   ltac:(rewrite R;exact A) ltac:(rewrite R;exact L) P K J)).
Qed.
Theorem step s t f fs base roof i n x:proper s->ptr (image s) ev (exec f)->
 layout (image s) f fs base roof i n->has cap (W n) s->has nlen x s->
 run guard s None t->complete (image s) f base roof n (actual n x) (image t).
Proof.
 intros C A L H X E. pose proof (floor _ _ _ _ _ _ _ L) as D. unfold PoolRule.limit in D.
 pose proof (fence _ _ _ _ _ _ _ L) as B.
 pose proof (WordData.lower s _ _ n (w2n x) (var _ _ _ H) (as_n _ _ _ (var _ _ _ X)) ltac:(lia) (word_span x)) as K.
 pose proof (Unpack.choice _ _ _ _ _ _ _ K E) as Y. unfold actual. destruct (n<?w2n x).
 - exact (raised _ _ _ _ _ _ _ _ _ C A L H X Y).
 - destruct (LoopCases.skip _ _ _ Y) as [_ ->];left;auto.
Qed.
Theorem size n j:n*2<2^64->j+1024<2^64->actual n (W j)=wanted n j /\ j<=wanted n j.
Proof.
 intros D H. unfold actual,wanted,pick. rewrite natural by lia.
 destruct (n<?j) eqn:B;[apply N.ltb_lt in B|apply N.ltb_ge in B;split;[reflexivity|lia]].
 destruct (n*2<?j) eqn:K.
 - rewrite Cyclic.small_add;rewrite natural;lia.
 - apply N.ltb_ge in K;rewrite natural;lia.
Qed.
