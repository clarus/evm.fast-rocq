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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord RoundBytes Quote QuoteTail QuoteEnd QuoteRead ChargeGas GradeTable CapacityRaise GradeRules GradeInvoke Expansion MemoryRule MemoryDebit MemoryBill SatBill LoadTemp StackMap ExpChecked BasicGas GradeCheck IssueCharge Store256 StoreBytes SwapRule MemoryWrite .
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

Definition index:=strlit "s".
Definition finish:=Seq (issue (strlit "pc_add") [lit 1]) (panLang.Return (lit 0)).
Definition store:=issue StoreBytes.emit [ref (strlit "value");pos index].
Definition store8:=StoreByte (pos index) (Op And [RField 0 (ref (strlit "value"));lit 255]).
Definition writes n p:=forall f base width s t off,proper s->ptr (image s) ev (exec f)->
 FrameStore.read (image s) (exec f) 24=base->has index (saturated off) s->
 PaintWord.part base width (word_add base (saturated off)) n->
 run p s None t->PaintCode.delta base width s t.
Lemma full:writes 32 store.
Proof.
 intros f base width s t off P C A X H E. destruct (FrameCall.regular _ _ _ _ P E) as (vs&u&R&(x&F)&->).
 cbn [OPT_MMAP] in R.
 destruct (eval s (ref (strlit "value"))) as [val|],(eval s (pos index)) as [v|] eqn:K;try discriminate R.
 rewrite (location _ _ _ _ _ _ C A X K) in R;injection R as <-.
 exact (Store256.effect _ _ _ s _ _ _ P H F).
Qed.
Lemma single:writes 1 store8.
Proof.
 intros f base width s t off P C A X H E.
 assert (Y:exists v,eval s (pos index)=Some v).
 { destruct E as [E _];unfold store8 in E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (eval s (pos index));[eauto|discriminate E]. }
 destruct Y as (v&Y). rewrite (location _ _ _ _ _ _ C A X Y) in Y.
 pose proof (PaintWord.subrange _ _ _ _ 0 H ltac:(lia)) as K;unfold plus,W in K;rewrite (proj1 WORD_ADD_0) in K.
 exact (proj1 (proj2 (PaintWord.byte _ _ _ _ _ _ _ _ (proj1 H) K Y E))).
Qed.
Definition noerr p:=forall s r t,proper s->Trap.relevant r->run (Seq p finish) s r t->
 exists u,run p s None u /\ run finish u r t.
Lemma short:noerr store8.
Proof.
 intros s r t P T E. destruct (Unpack.separate _ _ _ _ _ E) as [[W0 [F H]]|J];[|exact J].
 unfold store8 in F;rewrite evaluate_unfold in F;cbn [evaluate_body] in F.
 repeat match type of F with context[match ?z with _=>_ end]=>destruct z end;
 injection F as X Y;subst;try contradiction;exfalso;exact (proj1 H eq_refl).
Qed.
Lemma long:noerr store.
Proof. intros s r t P T E;exact (SafeCall.prefix _ _ _ _ _ _ (SafeCall.known StoreBytes.emit eq_refl) P T E). Qed.
Definition tail p:= DecCall index One SatWord.sat [ref QuoteRead.src] (Seq p finish).
Lemma process Q n p:guard Q->0<n->n<2^64->writes n p->noerr p->
 forall budget,IssueCharge.charged Q budget n (tail p).
Proof.
 intros (A&B&U) L H M Y budget s off r t P X I E. apply Trap.required;intros T.
 destruct (MemoryWrite.paid _ _ _ _ _ index _ _ _ P T X I E) as (u&h&C&K&[(b1&(f&fs&D&J&->)&Z&R) F]&G&O).
 destruct (B _ _ _ D J R) as (base&roof&i&k&W0&_).
 destruct (Y _ _ _ C T G) as (u1&E1&E2).
 pose proof (bound _ _ _ _ _ _ _ off (amount0 n) n D W0 F eq_refl L H) as V0.
 destruct (M _ _ _ u _ off C (proj1 (proj1 D)) (address _ _ _ _ _ _ _ W0) K V0 E1) as [G1 [_ W1]].
 pose proof (MemoryWrite.after _ _ (image u1) _ _ _ _ _ _ _ U D J R W0 Z G1 W1) as I1.
 rewrite O;exact (SwapRule.pc_ok _ 1 (BasicGas.counter _ (proj1 A)) _ _ _ _ (outcome_ok _ _ _ _ C E1) I1 E2).
Qed.
Ltac solve_store cd n p B T :=
 intros Q H;apply (GradeRules.sound _ _ _ _ cd);
 do 2 (apply (GradeInvoke.binding _ _ _ _ _ _ _ Open Open Open Closed);
 [intros s vs _;apply BasicGas.pop;exact (proj1 (proj1 H))|reflexivity|]);
 apply (IssueCharge.after _ n (tail p));
 [split;[exact (proj1 (proj2 H))|exact (proj1 (proj2 (proj1 H)))]|
 exact (process _ n p H ltac:(lia) ltac:(lia) B T)].
Theorem mstore:forall Q,guard Q->specification (with_guard Q) (strlit "op_mstore") Charged.
Proof. solve_store code_op_mstore 32 store full long. Qed.
Theorem mstore8:forall Q,guard Q->specification (with_guard Q) (strlit "op_mstore8") Charged.
Proof. solve_store code_op_mstore8 1 store8 single short. Qed.
