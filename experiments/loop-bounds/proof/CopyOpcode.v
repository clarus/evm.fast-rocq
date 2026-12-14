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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord RoundBytes Quote QuoteTail QuoteEnd QuoteRead ChargeGas GradeTable CapacityRaise GradeRules GradeInvoke Expansion MemoryRule MemoryDebit MemoryBill SatBill LoadTemp StackMap ExpChecked BasicGas GradeCheck IssueCharge Store256 StoreBytes SwapRule MemoryWrite StoreOpcode EndFrame EndOpcode CopyPrefix CopyPayment BorrowWrite CopyTarget CopyGrade CopyExit .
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
Import CopyTarget.
Import CopyGrade.
Import CopyExit.

Lemma code_op_returndatacopy : FLOOKUP installed (strlit "op_returndatacopy")=Witness.binding guestFn_op_returndatacopy.
Proof. exact (eq_refl (Witness.binding guestFn_op_returndatacopy) <: FLOOKUP installed (strlit "op_returndatacopy")=Witness.binding guestFn_op_returndatacopy). Qed.
Lemma code_copy_from_buffer : FLOOKUP installed (strlit "copy_from_buffer")=Witness.binding guestFn_copy_from_buffer.
Proof. exact (eq_refl (Witness.binding guestFn_copy_from_buffer) <: FLOOKUP installed (strlit "copy_from_buffer")=Witness.binding guestFn_copy_from_buffer). Qed.
Lemma code_op_codecopy : FLOOKUP installed (strlit "op_codecopy")=Witness.binding guestFn_op_codecopy.
Proof. exact (eq_refl (Witness.binding guestFn_op_codecopy) <: FLOOKUP installed (strlit "op_codecopy")=Witness.binding guestFn_op_codecopy). Qed.
Lemma code_op_calldatacopy : FLOOKUP installed (strlit "op_calldatacopy")=Witness.binding guestFn_op_calldatacopy.
Proof. exact (eq_refl (Witness.binding guestFn_op_calldatacopy) <: FLOOKUP installed (strlit "op_calldatacopy")=Witness.binding guestFn_op_calldatacopy). Qed.
Definition copy:=strlit "copy_from_buffer".
Definition pop key p:=DecCall key Quartet.four (strlit "stack_pop") [] p.
Definition body usebase:=pop src (pop (start usebase) (pop count (initial usebase (exit_code usebase)))).
Lemma before Q usebase key p:BasicGas.access Q->basekey<>key->covered Q usebase p->
 covered Q usebase (pop key p).
Proof.
 intros M A B s budget r t P D I E.
 destruct (binding_run _ _ _ _ _ _ _ _ P E) as (u&z&(vs&F&G)&T).
 pose proof (Grade.call _ Open Open Open _ _ _ _ _ _ (BasicGas.pop _ M vs) eq_refl P I G) as N0.
 destruct T as [(v&h&->&_&J&->)|(Z&->&->)].
 - refine (B (Meter.later s key v u) _ _ _ (from_end _ _ _ _ _ P G) _ N0 J).
   intros H;apply CellVars.later;[exact A|apply D,H].
 - destruct z as [[]|];try contradiction;exact N0.
Qed.
Lemma action Q usebase:MemoryWrite.guard Q->covered Q usebase (body usebase).
Proof.
 intros M. unfold body. do 3 (apply before;[exact (proj1 (proj1 M))|destruct usebase;discriminate|]).
 apply CopyExit.done,M.
Qed.
Theorem ret Q:MemoryWrite.guard Q->specification (with_guard Q) (strlit "op_returndatacopy") Charged.
Proof.
 intros M;apply (GradeRules.sound _ _ _ _ code_op_returndatacopy).
 intros s budget r t P I E. exact (action _ false M _ _ _ _ P ltac:(discriminate) I E).
Qed.
Lemma copied Q (a b:panSem.v 64):MemoryWrite.guard Q->callee (with_guard Q) copy [V (W 3);a;b] Charged.
Proof.
 intros M s n r t P I R (p&l0&ret0&A&F&_). unfold lookup_code,copy in A;rewrite code_copy_from_buffer in A.
 cbn [Witness.binding guestFn_copy_from_buffer] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as V1 U Z;subst p l0 ret0.
 match type of F with run _ ?g _ _=>set (m0:=g) in * end.
 exact (action _ true M m0 n r t P (fun _=>eq_refl) (ex_intro _ n (conj I (conj (N.le_refl _) R))) F).
Qed.
Lemma call Q e expr: MemoryWrite.guard Q->
 ensures (with_guard Q) Charged (Seq (issue copy [lit 3;e;expr]) (panLang.Return (lit 0))) Open Closed.
Proof.
 intros M; eapply GradeRules.seq;[|apply (GradeRules.exit _ _ _ Charged);reflexivity].
 apply (GradeInvoke.direct _ _ _ _ (Some None) Open Charged Charged Charged);try reflexivity.
 intros s vs H. cbn [OPT_MMAP] in H;destruct (eval s e),(eval s expr);try discriminate H.
 injection H as <-;exact (copied _ _ _ M).
Qed.
Theorem code Q:MemoryWrite.guard Q->specification (with_guard Q) (strlit "op_codecopy") Charged.
Proof. intros M;apply (GradeRules.sound _ _ _ _ code_op_codecopy). apply call;exact M. Qed.
Theorem data Q:MemoryWrite.guard Q->specification (with_guard Q) (strlit "op_calldatacopy") Charged.
Proof. intros M;apply (GradeRules.sound _ _ _ _ code_op_calldatacopy). apply GradeRules.dec,call;exact M. Qed.
