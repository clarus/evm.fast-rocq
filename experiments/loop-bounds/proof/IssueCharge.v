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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord RoundBytes Quote QuoteTail QuoteEnd QuoteRead ChargeGas GradeTable CapacityRaise GradeRules GradeInvoke Expansion MemoryRule MemoryDebit MemoryBill SatBill LoadTemp StackMap ExpChecked BasicGas GradeCheck .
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

Definition size n:=panLang.RStruct [lit n;lit 0;lit 0;lit 0] :exp 64.
Definition amount0 n:=assemble (W n) (W 0) (W 0) (W 0).
Definition bill n:=issue SatBill.name [lit 3;ref QuoteRead.src;size n].
Definition charged Q budget n p:=forall s off r t,proper s->CellVars.data s QuoteRead.src off->
 paid Q Charged budget off (amount0 n) (image s)->run p s r t->
 post (with_guard Q) Charged Closed budget r (image t).
Lemma invoke Q s budget n r t:MemoryDebit.safe Q->proper s->Trap.relevant r->
 has_level (with_guard Q) Open budget (image s)->run (bill n) s r t->
 stopped Q budget r (image t) \/ (r=None /\ exists off,CellVars.data t QuoteRead.src off /\ paid Q Charged budget off (amount0 n) (image t)).
Proof.
 intros M P T I E. destruct (Unpack.direct (Some None) _ _ _ _ _ P E) as (u&z&(vs&F&A)&H).
 change (OPT_MMAP (eval s) [lit 3;ref QuoteRead.src;size n]=Some vs) in F.
 cbn [OPT_MMAP] in F. destruct (eval s (ref QuoteRead.src)) as [off|] eqn:K;[|discriminate F].
 change (Some [V (W 3);off;amount0 n]=Some vs) in F;injection F as <-.
 destruct H as [(v&->&[-> ->])|(Y&<-&->)].
 - destruct (SatBill.effect _ _ _ (Some (panSem.Return v)) _ _ _ (W 3) M P Logic.I I ltac:(change (0<3);lia) A) as [[_ H]|(v1&_&B)].
   + destruct (H Closed Closed) as (k&_&D);contradiction.
   + right;split;[reflexivity|exists off;split;[exact K|exact B]].
 - destruct (SatBill.effect _ _ _ _ _ _ _ (W 3) M P T I ltac:(change (0<3);lia) A) as [B|(v&->&_)].
   + left;exact B.
   + contradiction.
Qed.
Lemma after Q n p:MemoryDebit.safe Q->(forall budget,charged Q budget n p)->
 ensures (with_guard Q) Charged (Seq (bill n) p) Open Closed.
Proof.
 intros M A s budget r t P I E. apply Trap.required;intros T.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W0 F]|(u&F&J)].
 - destruct (invoke _ _ _ n _ _ M P T I F) as [[_ N0]|[H _]];[apply N0|contradiction].
 - destruct (invoke _ _ _ n None _ M P Logic.I I F) as [[N0 _]|[_ (off&X&K)]];[contradiction|].
   exact (A _ _ _ _ _ (outcome_ok _ _ _ _ P F) X K J).
Qed.
Definition addr:=Op Add [FrameCode.field ev 24;ref (strlit "s")].
Definition tail:=DecCall (strlit "s") One SatWord.sat [ref QuoteRead.src]
 (DecCall (strlit "v") Quartet.four (strlit "u256_from_be") [addr;lit 32] (LoadTemp.finish (lit 1))).
Lemma walk:GradeCheck.walk (GradeTable.lookup ExpChecked.common) Charged tail Charged=Some Closed.
Proof. vm_cast_no_check (eq_refl (Some Closed)). Qed.
Lemma code_op_mload : FLOOKUP installed (strlit "op_mload")=Witness.binding guestFn_op_mload.
Proof. exact (eq_refl (Witness.binding guestFn_op_mload) <: FLOOKUP installed (strlit "op_mload")=Witness.binding guestFn_op_mload). Qed.
Lemma code_op_mstore : FLOOKUP installed (strlit "op_mstore")=Witness.binding guestFn_op_mstore.
Proof. exact (eq_refl (Witness.binding guestFn_op_mstore) <: FLOOKUP installed (strlit "op_mstore")=Witness.binding guestFn_op_mstore). Qed.
Lemma code_op_mstore8 : FLOOKUP installed (strlit "op_mstore8")=Witness.binding guestFn_op_mstore8.
Proof. exact (eq_refl (Witness.binding guestFn_op_mstore8) <: FLOOKUP installed (strlit "op_mstore8")=Witness.binding guestFn_op_mstore8). Qed.
Lemma code_op_return : FLOOKUP installed (strlit "op_return")=Witness.binding guestFn_op_return.
Proof. exact (eq_refl (Witness.binding guestFn_op_return) <: FLOOKUP installed (strlit "op_return")=Witness.binding guestFn_op_return). Qed.
Lemma code_op_revert : FLOOKUP installed (strlit "op_revert")=Witness.binding guestFn_op_revert.
Proof. exact (eq_refl (Witness.binding guestFn_op_revert) <: FLOOKUP installed (strlit "op_revert")=Witness.binding guestFn_op_revert). Qed.
Theorem load Q:StackMap.stack_guard Q->MemoryRule.rules Q->
 specification (with_guard Q) (strlit "op_mload") Charged.
Proof.
 intros M R. pose proof (proj1 (proj2 M)) as A.
 apply (GradeRules.sound _ _ _ _ code_op_mload).
 apply (GradeInvoke.binding _ _ _ _ _ _ _ Open Open Open Closed);
 [intros s vs _;apply BasicGas.pop;exact (proj1 M)|reflexivity|].
 apply (after _ 32 tail (conj R A)).
 intros budget s off r t P _ [I _] E.
 exact (GradeCheck.correct _ _ _ (GradeTable.ok _ _ (CoreWrites.checks _ A) (LoadTemp.shared _ M))
   _ _ _ walk _ _ _ _ P I E).
Qed.
