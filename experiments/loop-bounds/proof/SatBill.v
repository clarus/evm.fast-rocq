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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord RoundBytes Quote QuoteTail QuoteEnd QuoteRead ChargeGas GradeTable CapacityRaise GradeRules GradeInvoke Expansion MemoryRule MemoryDebit MemoryBill .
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

Definition collect key e p:=DecCall key One Saturating.add [e;price] (bill (ref key) grow p).
Definition received Q l budget off lenval s r t p:= stopped Q budget r (image t) \/
 exists u h,proper u /\ paid Q l budget off lenval (image u) /\ run p u r h /\ image t=image h /\
 (forall key val,key<>strlit "cost"->key<>strlit "total"->CellVars.data s key val->CellVars.data u key val).
Lemma positive a x:0<w2n a->cost (Saturating.clamp a x)=Charged.
Proof.
 intros A;unfold cost;rewrite Saturating.top.
 destruct (_=?0) eqn:B;[apply N.eqb_eq in B;unfold ReachGuard.last in B;lia|reflexivity].
Qed.
Lemma pays a x:w2n x<=w2n (Saturating.clamp a x).
Proof. rewrite Saturating.top;pose proof (SatWord.numeric x);lia. Qed.
Lemma run_bill Q s budget r t key e p off lenval a x i k:safe Q->proper s->Trap.relevant r->
 has_level (with_guard Q) Open budget (image s)->sized (image s) i->
 (key=strlit "cost" \/ key=strlit "total")->gives s e a->0<w2n a->
 CellVars.data s keyx (pair x (W k))->round_ok i k->k<2^64->(x<>W ReachGuard.last->cover (i+k) off lenval)->
 run (collect key e p) s r t->received Q Charged budget off lenval s r t p.
Proof.
 intros M P T I D B A H Y K U L E.
 pose proof (proj1 (fields _ _ _ Y)) as X.
 destruct (exposed _ _ Saturating.add _ _ _ _ _ (SafeCall.known Saturating.add eq_refl) P T E)
   as (vs&v&u&h&F&G&_&J&->).
 cbn [OPT_MMAP] in F;unfold gives in A,X;rewrite A,X in F;injection F as <-.
 destruct (Saturating.added _ _ _ _ _ G) as [Z W0];injection Z as ->.
 set (g:=Meter.later s key (V (Saturating.clamp a x)) u) in *.
 assert (Y1:CellVars.data g keyx (pair x (W k))).
 { unfold g,Meter.later;apply CellVars.other;[destruct B as [-> | ->];discriminate|exact Y]. }
 assert (G1:image g=image s) by exact W0.
 pose proof (from_end _ _ _ _ _ P G) as C.
 pose proof (MemoryBill.charge Q g budget r h Charged (ref key) grow p off lenval
  (Saturating.clamp a x) x i k M C T ltac:(rewrite G1;exact I) ltac:(rewrite G1;exact D)
  (or_intror eq_refl) ltac:(rewrite positive by assumption;reflexivity) (pays a x) K U L
  (WordData.local _ _ _) (proj2 (fields _ _ _ Y1)) (fun u1=>MemoryBill.raised _ _ _ _ Y1) J) as R.
 destruct R as [N0|(u1&P1&X1&U1&F1)];[left;exact N0|right].
 exists u1,h;split;[exact P1|split;[exact U1|split;[exact F1|split;[reflexivity|]]]].
 intros key1 val B1 B2 D1. unfold CellVars.data;rewrite X1.
 change (CellVars.data g key1 val). unfold g,Meter.later;apply CellVars.other;[destruct B as [-> | ->];assumption|exact D1].
Qed.
Definition name:=strlit "charge_with_memory".
Definition success:=panLang.Return (lit 0) :prog 64.
Definition body:=DecCall keyx (Comb [One;One]) Quote.total [ref QuoteRead.src;ref QuoteRead.count]
 (collect (strlit "total") (ref (strlit "base")) success).
Lemma actual:routine guestFn_charge_with_memory=body.
Proof. reflexivity. Qed.
Definition done Q budget off lenval r m:=stopped Q budget r m \/
 (exists v,r=Some (panSem.Return v) /\ paid Q Charged budget off lenval m).
Lemma effect Q s budget r t off lenval a: safe Q->proper s->Trap.relevant r->
 has_level (with_guard Q) Open budget (image s)->0<w2n a->
 from s name [V a;off;lenval] r t->done Q budget off lenval r (image t).
Proof.
 intros M P T I H (p&l0&ret0&A&F&_). unfold lookup_code,name in A;rewrite code_charge_with_memory in A.
 cbn [Witness.binding guestFn_charge_with_memory] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as V1 U Z;subst p l0 ret0.
 match type of F with run _ ?g _ _=>set (m0:=g) in * end.
 change (run body m0 r t) in F.
 destruct (has_pair m0 (ref QuoteRead.src) (ref QuoteRead.count) Q off lenval _ _ _ _ M P T I eq_refl eq_refl F)
 as (u&h&x&k&i&C&Y&B&K&D&G&U1&L&J&R).
 assert (A1:gives u (ref (strlit "base")) a) by (apply CellVars.field;apply K;[discriminate|reflexivity]).
 destruct (run_bill Q u budget r h (strlit "total") _ _ off lenval a x i k M C T
   ltac:(rewrite Y;exact I) D (or_intror eq_refl) A1 H B G U1 L J) as [N0|(u1&h1&C1&P1&F1&Y1&_)].
 - rewrite R;left;exact N0.
 - destruct (Unpack.leave _ _ _ _ F1) as (v&_&->&->). right;exists v. split;[reflexivity|rewrite R,Y1;exact P1].
Qed.
