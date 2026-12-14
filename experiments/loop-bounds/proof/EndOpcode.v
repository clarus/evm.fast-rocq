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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord RoundBytes Quote QuoteTail QuoteEnd QuoteRead ChargeGas GradeTable CapacityRaise GradeRules GradeInvoke Expansion MemoryRule MemoryDebit MemoryBill SatBill LoadTemp StackMap ExpChecked BasicGas GradeCheck IssueCharge Store256 StoreBytes SwapRule MemoryWrite StoreOpcode EndFrame .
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

Definition tail rev:=DecCall (strlit "n") One sat [ref QuoteRead.count]
 (DecCall (strlit "s") One sat [ref QuoteRead.src] (record rev)).
Definition debit rev:=DecCall keyx (Comb [One;One]) Quote.total [ref QuoteRead.src;ref QuoteRead.count]
 (MemoryBill.bill price MemoryBill.grow (tail rev)).
Lemma paid Q rev s r t off lenval budget:preserve Q->proper s->Trap.relevant r->
 MemoryBill.paid Q Open budget off lenval (image s)->CellVars.data s QuoteRead.src off->
 CellVars.data s QuoteRead.count lenval->
 run (tail rev) s r t->post (with_guard Q) Terminal Closed budget r (image t).
Proof.
 intros M P T I A B E.
 destruct (exposed _ _ sat _ _ _ _ _ (SafeCall.known sat eq_refl) P T E) as (vs&v&u&h&F&G&_&Y&->).
 cbn [OPT_MMAP] in F;rewrite (CellVars.field _ _ _ B) in F;injection F as <-.
 pose proof (SatWord.computed _ _ _ _ G) as ->.
 pose proof (SafeCall.silent sat _ _ _ _ eq_refl P G) as Z.
 pose proof (from_end _ _ _ _ _ P G) as C.
 set (s1:=Meter.later s (strlit "n") (V (saturated lenval)) u) in *.
 assert (A1:CellVars.data s1 QuoteRead.src off) by (unfold s1,Meter.later;apply CellVars.other;[discriminate|exact A]).
 destruct (exposed _ _ sat _ _ s1 _ _ (SafeCall.known sat eq_refl) C T Y) as (vs1&v1&u1&h1&F1&G1&_&Y1&->).
 cbn [OPT_MMAP] in F1;rewrite (CellVars.field _ _ _ A1) in F1;injection F1 as <-.
 pose proof (SatWord.computed _ _ _ _ G1) as ->.
 pose proof (SafeCall.silent sat _ _ _ _ eq_refl C G1) as Z1.
 set (s2:=Meter.later s1 (strlit "s") (V (saturated off)) u1) in *.
 change (image u=image u1) in Z1.
 refine (EndFrame.stored Q rev s2 r h1 off lenval budget M _ (WordData.local _ _ _) _ Y1).
 - change (MemoryBill.paid Q Open budget off lenval (image u1));rewrite <-Z1,<-Z;exact I.
 - apply (CellVars.later s1 u1);[discriminate|apply WordData.local].
Qed.
Definition guard Q:=MemoryWrite.guard Q /\ preserve Q.
Lemma ensures_ok Q rev:guard Q->ensures (with_guard Q) Terminal (debit rev) Open Closed.
Proof.
 intros [[M [R _]] B] s budget r t P I E. apply Trap.required;intros T.
 assert (A:MemoryDebit.safe Q) by exact (conj R (proj1 (proj2 M))).
 assert (K:exists off lenval,eval s (ref QuoteRead.src)=Some off /\ eval s (ref QuoteRead.count)=Some lenval).
 { destruct (binding_run _ _ _ _ _ _ _ _ P E) as (u&z&(vs&F&_)&_).
   cbn [OPT_MMAP] in F. destruct (eval s (ref QuoteRead.src)),(eval s (ref QuoteRead.count));try discriminate F;eauto. }
 destruct K as (off&lenval&X&Y).
 destruct (has_pair s _ _ Q off lenval _ _ _ _ A P T I X Y E)
 as (u&h&x&k&i&C&U&W0&K&D&G&U1&L&J&O). rewrite O.
 destruct (MemoryBill.charge Q u budget r h Open price MemoryBill.grow (tail rev) off lenval x x i k
   A C T ltac:(rewrite U;exact I) D (or_introl eq_refl) ltac:(unfold cost;destruct (_=?0);reflexivity)
   ltac:(lia) G U1 L (proj1 (fields _ _ _ W0)) (proj2 (fields _ _ _ W0))
   (fun u1=>MemoryBill.raised _ _ _ _ W0) J) as [[_ H]|(u1&C1&Z&V0&J1)];[apply H|].
 refine (paid Q rev _ _ _ off lenval budget B C1 T V0 _ _ J1).
 - unfold CellVars.data;rewrite Z;apply (K QuoteRead.src off);[discriminate|exact X].
 - unfold CellVars.data;rewrite Z;apply (K QuoteRead.count lenval);[discriminate|exact Y].
Qed.
Ltac solve_end cd rev :=
 intros Q H;apply (GradeRules.sound _ _ _ _ cd);
 do 2 (apply (GradeInvoke.binding _ _ _ _ _ _ _ Open Open Open Closed);
 [intros s vs _;apply BasicGas.pop;exact (proj1 (proj1 (proj1 H)))|reflexivity|]);
 exact (ensures_ok _ rev H).
Theorem returned:forall Q,guard Q->specification (with_guard Q) (strlit "op_return") Terminal.
Proof. solve_end code_op_return false. Qed.
Theorem reverted:forall Q,guard Q->specification (with_guard Q) (strlit "op_revert") Terminal.
Proof. solve_end code_op_revert true. Qed.
