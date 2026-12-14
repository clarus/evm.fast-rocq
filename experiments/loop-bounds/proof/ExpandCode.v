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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout .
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

Lemma code_extend_memory : FLOOKUP installed (strlit "extend_memory")=binding guestFn_extend_memory.
Proof. exact (eq_refl (binding guestFn_extend_memory) <: FLOOKUP installed (strlit "extend_memory")=binding guestFn_extend_memory). Qed.
Definition add:=strlit "expand_by".
Definition lenkey:=strlit "len".
Definition cap:=strlit "cap".
Definition nlen:=strlit "nlen".
Definition ncap:=strlit "ncap".
Definition expand:=strlit "extend_memory".
Definition difference:= Op Sub [ref ncap;ref cap] :exp 64.
Definition zero key e := issue (strlit "memzero") [Op Add [FrameCode.field ev 24;ref key];e].
Definition alloc:=issue FrameSpace.alloc [difference].
Definition after :=Seq alloc (Seq (zero cap difference) (put ev 40 (ref ncap))).
Definition clamp:=If (Cmp Lower (ref ncap) (ref nlen))
 (Assign Local ncap (Op Add [ref nlen;lit 1024])) Skip.
Definition grow:=Dec ncap One (Panop Mul [ref cap;lit 2]) (Seq clamp after).
Definition guard:=If (Cmp Lower (ref cap) (ref nlen)) grow Skip.
Definition finish:=Seq (zero lenkey (ref add)) (Seq (put ev 32 (ref nlen)) (panLang.Return (lit 0))).
Definition body:=Seq (If (Cmp Equal (ref add) (lit 0)) (panLang.Return (lit 0)) Skip)
 (Dec lenkey One (FrameCode.field ev 32) (Dec cap One (FrameCode.field ev 40)
 (Dec nlen One (Op Add [ref lenkey;ref add]) (Seq guard finish)))).
Lemma actual:routine guestFn_extend_memory=body.
Proof. reflexivity. Qed.
Lemma call s key e t f i x:proper s->ptr (image s) ev (exec f)->has key (W i) s->
 gives s e x->run (zero key e) s None t->
 exists u v,from s (strlit "memzero") [V (plus (read (image s) (exec f) 24) i);V x] (Some (panSem.Return v)) u /\
 t=set_locals (locals s) u.
Proof.
 intros P A I X E. destruct (FrameCall.regular _ _ _ _ P E) as (vs&u&R&(v&F)&->).
 cbn [OPT_MMAP] in R;unfold gives in X;rewrite X in R.
 destruct (eval s (Op Add _)) eqn:Y;[|discriminate R].
 destruct (FrameStore.sum _ _ _ _ Y) as (b&c&B&C&->).
 pose proof (FrameStore.scalar s ev 24 (exec f) _ A B) as Z. injection Z as ->.
 unfold has in I;unfold gives in C;cbn [eval ref] in C;rewrite I in C;injection C as <-.
 injection R as <-. exists u,v;auto.
Qed.
Lemma reserve_ok s t f fs base roof i n x:proper s->layout (image s) f fs base roof i n->
 has cap (W n) s->has ncap x s->run alloc s None t->
 n+w2n (word_sub x (W n))=w2n x /\ w2n base+w2n x<=w2n roof /\
 image t=reserve (image s) (next (plus base n) (w2n (word_sub x (W n)))) /\ locals t=locals s.
Proof.
 intros C L A B E. destruct (FrameCall.regular _ _ _ _ C E) as (vs&u&R&(v&F)&->).
 pose proof (WordData.sub _ _ _ _ _ (var _ _ _ B) (var _ _ _ A)) as X.
 unfold gives in X;cbn [OPT_MMAP] in R;unfold difference in R;rewrite X in R;injection R as <-.
 set (w:=word_sub x (W n)) in *. rewrite <- (id_n w) in F.
 assert (Y:w2n (plus base n)<=w2n roof).
 { pose proof (floor _ _ _ _ _ _ _ L) as H;unfold PoolRule.limit in H.
   pose proof (fence _ _ _ _ _ _ _ L) as D. rewrite Cyclic.small_add by lia;exact D. }
 destruct (FrameSpace.allocated _ _ _ _ _ _ C (end_ok _ _ _ _ _ _ _ L) (top_ok _ _ _ _ _ _ _ L) Y (word_span w) F) as [T K].
 destruct (MemoryLayout.raised _ _ _ _ _ _ _ x L T) as [J V0].
 split;[exact J|split;[exact V0|split;[exact K|reflexivity]]].
Qed.
