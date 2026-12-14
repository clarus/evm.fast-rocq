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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord RoundBytes .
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

Definition pair x y:=panSem.RStruct [V x;V y].
Definition extent off lenval:=w2n (saturated off)+w2n (saturated lenval).
Definition cover i off lenval:=saturated lenval=W 0 \/ extent off lenval<=i.
Definition round_ok i k:=k mod 32=0 \/ i+k=ReachGuard.last.
Definition spec i off lenval val:=exists x k,val=pair x (W k) /\ k<2^64 /\ round_ok i k /\
 (x<>W ReachGuard.last->cover (i+k) off lenval).
Lemma flat i off lenval : cover i off lenval->spec i off lenval (pair (W 0) (W 0)).
Proof.
 intros M. exists (W 0),0;split;[reflexivity|split;[lia|split;[left;reflexivity|]]].
 rewrite N.add_0_r;auto.
Qed.
Lemma no_room i off lenval :spec i off lenval (pair (W ReachGuard.last) (W 0)).
Proof. exists (W ReachGuard.last),0;split;[reflexivity|split;[lia|split;[left;reflexivity|contradiction]]]. Qed.
Lemma extra i off lenval x a:i mod 32=0->i<w2n a->(w2n a mod 32=0 \/ w2n a=ReachGuard.last)->
 extent off lenval<=w2n a->spec i off lenval (pair x (word_sub a (W i))).
Proof.
 intros H B K L. pose proof (word_span a) as U.
 rewrite <- (id_n a) at 1. rewrite minus_n by lia.
 exists x,(w2n a-i);split;[reflexivity|split;[lia|split;[unfold round_ok;lia|intros _;right;lia]]].
Qed.
Definition zero:=panLang.Return (panLang.RStruct [lit 0;lit 0]) :prog 64.
Definition full:=panLang.Return (panLang.RStruct [lit ReachGuard.last;lit 0]) :prog 64.
Definition charge:=strlit "memory_gas_cost".
Definition upper:=strlit "ca".
Definition lower:=strlit "cb".
Definition first:=strlit "before".
Definition last:=strlit "after".
Definition endp:=strlit "endp".
Definition cur:=strlit "cur".
Definition total:=strlit "extend_memory_cost1".
Definition diff akey bkey :=Op Sub [ref akey;ref bkey].
Definition finish:=Seq (If (Cmp Equal (ref upper) (lit ReachGuard.last)) full Skip)
 (panLang.Return (panLang.RStruct [diff upper lower;diff last first])).
Definition gas:=DecCall upper One charge [ref last] (DecCall lower One charge [ref first] finish).
Definition compare:=Seq (If (Cmp NotLower (ref first) (ref last)) zero Skip) gas.
Definition prices:=Dec cur One (FrameCode.field ev 32)
 (DecCall first One ceil [ref cur] (DecCall last One ceil [ref endp] compare)).
Definition check:=Seq (If (Cmp Equal (ref endp) (lit ReachGuard.last)) full Skip) prices.
Definition part:=DecCall endp One Saturating.add [ref (strlit "s");ref (strlit "n")] check.
Definition digits:=DecCall (strlit "s") One sat [ref (strlit "start")]
 (DecCall (strlit "n") One sat [ref (strlit "size")] part).
Definition body:=DecCall (strlit "z") One iz [ref (strlit "size")]
 (Seq (If (nz (ref (strlit "z"))) zero Skip) digits).
Lemma actual:routine guestFn_extend_memory_cost1=body.
Proof. reflexivity. Qed.
Lemma full_ok s t v i off lenval:run full s (Some (panSem.Return v)) t->spec i off lenval v.
Proof.
 intros E. destruct (LoopCases.ret (panLang.RStruct [lit ReachGuard.last;lit 0]) s _ _ (pair (W ReachGuard.last) (W 0)) eq_refl E) as [T _].
 injection T as ->. apply no_room.
Qed.
Lemma flat_ok s t v i off lenval:cover i off lenval->run zero s (Some (panSem.Return v)) t->spec i off lenval v.
Proof.
 intros A E. destruct (LoopCases.ret (panLang.RStruct [lit 0;lit 0]) s _ _ (pair (W 0) (W 0)) eq_refl E) as [T _].
 injection T as ->. apply flat,A.
Qed.
