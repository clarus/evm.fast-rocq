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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord RoundBytes Quote QuoteTail QuoteEnd QuoteRead ChargeGas GradeTable CapacityRaise GradeRules GradeInvoke Expansion MemoryRule MemoryDebit MemoryBill SatBill LoadTemp StackMap ExpChecked BasicGas GradeCheck IssueCharge Store256 StoreBytes SwapRule MemoryWrite StoreOpcode .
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

Definition result m f x y:=change (change m f 120 x) f 128 y.
Definition halt m f:=change m f 104 (W 0).
Definition address m f off:=word_add (read m (exec f) 24) (saturated off).
Definition preserve Q:=forall m f fs off lenval,chain m f fs->Q m (f::fs)->ready m->held m off lenval->
 let m1:=result m f (address m f off) (saturated lenval) in
 Q m1 (f::fs) /\ Q (halt m1 f) (f::fs).
Lemma ordinary m f fs x y:chain m f fs->ready m->PushWorld.kept_frame m (result m f x y) f fs.
Proof.
 intros P R. pose proof (PushWorld.ordinary m f fs 120 x P R ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as K.
 exact (PushWorld.trans _ _ _ _ _ K (PushWorld.ordinary _ _ _ 128 y (proj1 K) (proj1 (proj2 K))
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
Qed.
Lemma halted m f fs :chain m f fs->ready m->
 FrameChain.total (halt m f) (f::fs)<FrameChain.total m (f::fs).
Proof.
 intros C R. pose proof (BasicGas.halted _ _ _ (W 0) C R) as H.
 rewrite (CoreWrites.level _ _ _ 0 (W 0)
   (proj1 (CoreWrites.holds _ _ _ 104 (W 0) C ltac:(lia))) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in H;exact H.
Qed.
Definition finish rev:=Seq (if rev then Raise exception (lit 1) else put ev 104 (lit 0))
 (panLang.Return (lit 0)).
Definition record rev:=Seq (put ev 120 IssueCharge.addr)
 (Seq (put ev 128 (ref (strlit "n"))) (finish rev)).
Lemma finished Q rev s r t f fs budget:chain (image s) f fs->ready (image s)->
 FrameChain.total (image s) (f::fs)<=budget->Q (image s) (f::fs)->Q (halt (image s) f) (f::fs)->
 run (finish rev) s r t->post (with_guard Q) Terminal Closed budget r (image t).
Proof.
 intros C R H A B E. destruct rev.
 - destruct (ChargeGas.raised _ _ _ _ _ E) as (v&->&X). rewrite X;intros _.
   exact (Grade.delayed_open (with_guard Q) Open _ _ (ex_intro _ _ (conj
     (ex_intro _ f (ex_intro _ fs (conj C (conj A eq_refl)))) (conj H R)))).
 - destruct (FrameStore.saved _ _ _ _ _ _ _ _ _ (proj1 (proj1 C)) (lit_ok s 0) E) as (u&G&_&J).
   destruct (Unpack.leave _ _ _ _ J) as (z&_&->&->).
   change (has_level (with_guard Q) Terminal budget (image u));rewrite G.
   exists (FrameChain.total (halt (image s) f) (f::fs)). split;[|exact (N.lt_le_trans _ _ _ (halted _ _ _ C R) H)].
   exists f,fs;split;[exact (proj1 (holds _ _ _ 104 (W 0) C ltac:(lia)))|split;[exact B|reflexivity]].
Qed.
Lemma stored Q rev s r t off lenval budget:preserve Q->MemoryBill.paid Q Open budget off lenval (image s)->
 has (strlit "s") (saturated off) s->has (strlit "n") (saturated lenval) s->
 run (record rev) s r t->post (with_guard Q) Terminal Closed budget r (image t).
Proof.
 intros M [(k&(f&fs&C&I&->)&K&R) L] A B E.
 destruct (FrameStore.next_put s ev 120 _ _ _ _ _ (proj1 (proj1 C)) (atom_add _ _ _) E) as (u&x&X&Y&Z&G).
 assert (X0:x=address (image s) f off).
 { pose proof (MemoryWrite.location s f _ _ _ _ (proj1 (proj1 C)) eq_refl A X) as U. injection U;auto. }
 subst x. assert (P:ptr (image u) ev (exec f)) by (rewrite Y;exact (proj1 (proj1 C))).
 assert (B1:has (strlit "n") (saturated lenval) u) by (unfold has;rewrite Z;exact B).
 destruct (FrameStore.saved _ _ _ _ _ _ _ _ _ P (var _ _ _ B1) G) as (h&O&_&J).
 rewrite Y in O. destruct (M _ _ _ _ _ C I R L) as [T V0].
 destruct (ordinary _ _ _ (address (image s) f off) (saturated lenval) C R) as [C1 [R1 J1]].
 change (image h=result (image s) f (address (image s) f off) (saturated lenval)) in O.
 refine (finished _ rev h _ _ f fs _ _ _ _ _ _ J);rewrite O;try assumption;lia.
Qed.
