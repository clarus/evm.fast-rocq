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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord RoundBytes Quote QuoteTail QuoteEnd QuoteRead ChargeGas GradeTable CapacityRaise GradeRules GradeInvoke Expansion MemoryRule MemoryDebit MemoryBill SatBill LoadTemp StackMap ExpChecked BasicGas GradeCheck IssueCharge Store256 StoreBytes SwapRule MemoryWrite StoreOpcode EndFrame EndOpcode CopyPrefix CopyPayment BorrowWrite CopyTarget CopyGrade .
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

Definition gate:=If (Cmp Lower (FrameCode.field ev 152) (ref Quote.endp))
 (Raise exception (lit 9)) Skip.
Definition check:=DecCall old One sat [ref (start false)]
 (DecCall Quote.endp One Saturating.add [ref old;ref nkey] (Seq gate (ready0 false))).
Definition exit_code usebase:=if usebase then ready0 true else check.
Lemma keep s u key off lenval k v:key<>src->key<>nkey->key<>keyx->locals_ok off lenval k s->
 locals_ok off lenval k (Meter.later s key v u).
Proof.
 intros A B C [[D X] (x&Y)];split;[split|exists x].
 - unfold Meter.later;apply CellVars.other;[congruence|exact D].
 - apply CellVars.later;[congruence|exact X].
 - unfold Meter.later;apply CellVars.other;[congruence|exact Y].
Qed.
Definition finish Q s r t budget off lenval i k p:=proper s->Trap.relevant r->
 locals_ok off lenval k s->sized (image s) i->has_level (with_guard Q) Charged budget (image s)->
 round_ok i k->k<2^64->cover (i+k) off lenval->
 run p s r t->post (with_guard Q) Charged Closed budget r (image t).
Lemma finish_if Q s r t budget off lenval i k:MemoryWrite.guard Q->
 finish Q s r t budget off lenval i k (Seq gate (ready0 false)).
Proof.
 intros M P T A S H K B F E. destruct (Unpack.separate _ _ _ _ _ E) as [[W0 X]|(u&X&J)];
 destruct (FrameFields.fork _ _ _ _ _ _ X) as (w&_&U);destruct (negb _).
 - exact (GradeRules.throw _ Charged _ _ _ _ _ _ _ P H U).
 - contradiction (W0 (proj1 (LoopCases.skip _ _ _ U))).
 - destruct (GradeRules.raised _ _ _ _ _ U) as (v&Y&_);discriminate Y.
 - destruct (LoopCases.skip _ _ _ U) as [_ ->].
   exact (CopyGrade.received _ false _ _ _ _ _ _ _ _ M P T A S H K B F J).
Qed.
Lemma passed Q budget off lenval i k key fn xs p:key<>src->key<>nkey->key<>keyx->
 NoEvmErr.safe fn->HeapTest.marked SafeCall.simple fn=true->
 (forall s r t,finish Q s r t budget off lenval i k p)->
 forall s r t,finish Q s r t budget off lenval i k (DecCall key One fn xs p).
Proof.
 intros D X Y N0 Z M s r t P T A S H K B F E.
 destruct (exposed _ _ _ _ _ _ _ _ N0 P T E) as (vs&v&u&h&_&G&_&J&->).
 pose proof (SafeCall.silent _ _ _ _ _ Z P G) as U.
 set (g:=Meter.later s key v u) in *.
 assert (G1:image g=image s) by exact (eq_sym U).
 exact (M g r h (from_end _ _ _ _ _ P G) T (keep _ _ _ _ _ _ _ D X Y A)
  ltac:(rewrite G1;exact S) ltac:(rewrite G1;exact H) K B F J).
Qed.
Lemma final Q usebase budget off lenval i k:MemoryWrite.guard Q->
 forall s r t,finish Q s r t budget off lenval i k (exit_code usebase).
Proof.
 intros M. destruct usebase.
 - intros;exact (CopyGrade.received _ true _ _ _ _ _ _ _ _ M).
 - unfold exit_code,check.
   apply passed;[discriminate|discriminate|discriminate|apply SafeCall.known;reflexivity|reflexivity|].
   apply passed;[discriminate|discriminate|discriminate|apply SafeCall.known;reflexivity|reflexivity|].
   intros;apply finish_if;exact M.
Qed.
Definition covered Q usebase p:=forall s budget r t,proper s->sourced usebase s->
 has_level (with_guard Q) Open budget (image s)->run p s r t->post (with_guard Q) Charged Closed budget r (image t).
Lemma done Q usebase:MemoryWrite.guard Q->covered Q usebase (initial usebase (exit_code usebase)).
Proof.
 intros M s budget r t P D I E. apply Trap.required;intros T.
 assert (A:MemoryDebit.safe Q) by exact (conj (proj1 (proj2 M)) (proj1 (proj2 (proj1 M)))).
 destruct (CopyPayment.effect _ _ _ _ _ _ _ A P T I D E) as [[_ H]|(u&h&off&lenval&i&k&C&X&S&H&K&B&F&G&Y)].
 - apply H.
 - rewrite Y;exact (final _ _ _ _ _ _ _ M _ _ _ C T X S H K B F G).
Qed.
