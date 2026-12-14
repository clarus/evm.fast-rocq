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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord RoundBytes Quote QuoteTail QuoteEnd QuoteRead ChargeGas GradeTable CapacityRaise GradeRules GradeInvoke Expansion MemoryRule MemoryDebit MemoryBill SatBill LoadTemp StackMap ExpChecked BasicGas GradeCheck IssueCharge Store256 StoreBytes SwapRule MemoryWrite StoreOpcode EndFrame EndOpcode CopyPrefix CopyPayment BorrowWrite .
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
Import MemoryWrite Grade.
Import CoreWrites FrameFields FrameStore Grade.
Implicit Types (rev:bool).
Import EndFrame.
Import Grade FrameFields FrameStore WordData.
Implicit Types (usebase:bool).
Import CopyPrefix.
Import CopyPayment.

Definition dest:=strlit "ms".
Definition raw:=strlit "ds".
Definition old:=strlit "rs".
Definition start usebase:=if usebase then strlit "dstart" else strlit "rstart".
Definition buffer e expr arg:=issue CopySlice.name [e;expr;arg;ref nkey;MemoryWrite.pos dest].
Definition move:=issue (strlit "memcpy") [MemoryWrite.pos dest;Op Add [FrameCode.field ev 144;ref old];ref nkey].
Definition step usebase:=if usebase then DecCall raw One sat [ref (start true)]
 (buffer (ref CopySlice.buf) (ref CopySlice.bl) (ref raw)) else move.
Definition write usebase:=DecCall dest One sat [ref src] (step usebase).
Definition tail usebase:=Seq (If (nz (ref nkey)) (write usebase) Skip) StoreOpcode.finish.
Definition ready0 usebase:=Seq (issue ExpandCode.expand [MemoryBill.grow]) (tail usebase).
Definition lookup s a x:=ptr (image s) ev a /\ FrameStore.read (image s) a 24=x.
Definition valid p:=forall f base width off lenval s t,proper s->ptr (image s) ev (exec f)->
 FrameStore.read (image s) (exec f) 24=base->has dest (saturated off) s->has nkey (saturated lenval) s->
 in_bounds base width (word_add base (saturated off)) (w2n (saturated lenval))->
 run p s None t->PaintCode.delta base width s t.
Lemma regular e expr arg:valid (buffer e expr arg).
Proof.
 intros f base width off lenval s t P C A D X H E.
 destruct (FrameCall.regular _ _ _ _ P E) as (vs&u&R&(x&F)&->).
 cbn [OPT_MMAP] in R;rewrite (var _ _ _ X) in R.
 destruct (eval s e),(eval s expr),(eval s arg),(eval s (MemoryWrite.pos dest)) as [v4|] eqn:K;try discriminate R.
 rewrite (MemoryWrite.location _ _ _ _ _ _ C A D K) in R.
 destruct (MarkBack.args _ _ _ _ F) as (a&b&c&d&y&->).
 injection R as _ _ _ B Y;subst y d.
 replace (saturated lenval) with (W (w2n (saturated lenval))) in F by apply id_n.
 exact (CopyAvailable.effect _ _ _ _ s u a c b x P H F).
Qed.
Lemma returned:valid move.
Proof.
 intros f base width off lenval s t P C A D X H E.
 destruct (FrameCall.regular _ _ _ _ P E) as (vs&u&R&(x&F)&->).
 cbn [OPT_MMAP] in R;rewrite (var _ _ _ X) in R.
 destruct (eval s (MemoryWrite.pos dest)) as [v|] eqn:K;[|discriminate R].
 rewrite (MemoryWrite.location _ _ _ _ _ _ C A D K) in R.
 destruct (eval s (Op Add _)) as [v1|] eqn:K1;[|discriminate R].
 destruct (FrameStore.atom_add _ _ _ _ K1) as (y&->).
 injection R as <-.
 replace (saturated lenval) with (W (w2n (saturated lenval))) in F by apply id_n.
 exact (proj2 (PaintEffect.inside _ _ _ y _ s _ u H F)).
Qed.
Lemma both usebase:valid (step usebase).
Proof.
 destruct usebase;[|exact returned]. intros f base width off lenval s t P C A D X H E.
 destruct (BorrowWrite.after _ _ _ _ _ _ _ P E) as (v&u&h&(vs&_&F)&_&J&->).
 pose proof (SafeCall.silent sat _ _ _ _ eq_refl P F) as U.
 set (g:=Meter.later s raw v u) in *.
 assert (Y:image g=image s) by exact (eq_sym U).
 pose proof (regular (ref CopySlice.buf) (ref CopySlice.bl) (ref raw)
   f base width off lenval g h (from_end _ _ _ _ _ P F) ltac:(rewrite Y;exact C) ltac:(rewrite Y;exact A)
   (CellVars.later s u raw dest v _ ltac:(discriminate) D) (CellVars.later s u raw nkey v _ ltac:(discriminate) X) H J) as K.
 change (PaintCode.delta base width s h). unfold PaintCode.delta.
 change (image u=image s) in Y;unfold image in Y;injection Y as G L.
 rewrite <-G,<-L,<- (CellVars.endian _ _ _ _ _ F);exact K.
Qed.
