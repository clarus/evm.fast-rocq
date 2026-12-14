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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord RoundBytes Quote QuoteTail QuoteEnd QuoteRead ChargeGas GradeTable CapacityRaise GradeRules GradeInvoke Expansion MemoryRule MemoryDebit MemoryBill SatBill LoadTemp StackMap ExpChecked BasicGas GradeCheck IssueCharge Store256 StoreBytes SwapRule MemoryWrite StoreOpcode EndFrame EndOpcode CopyPrefix .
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

Lemma run_quote Q usebase p off lenval w s budget r t:
 MemoryDebit.safe Q->proper s->Trap.relevant r->has_level (with_guard Q) Open budget (image s)->
 sourced usebase s->keys off lenval s->has wkey w s->w2n w<2^59->
 CellVars.data s count lenval->
 run (DecCall keyx (Comb [One;One]) Quote.total [ref src;ref count]
 (DecCall costkey One Saturating.add [per_word usebase;MemoryBill.price]
 (Seq (issue GradeTable.charge [ref costkey]) p))) s r t->obtained Q budget p r t.
Proof.
 intros M P T I D [A B] Y W0 Z E.
 destruct (has_pair s _ _ Q off lenval _ _ _ _ M P T I (CellVars.field _ _ _ A) (CellVars.field _ _ _ Z) E)
 as (u&h&x&k&i&C&U&X&L&H&K&V0&G&J&O).
 assert (B1:sourced usebase u) by (intros R;apply (L basekey (V (W 3)));[discriminate|apply D,R]).
 assert (Y1:has wkey w u) by (apply (L wkey (V w));[discriminate|assumption]).
 assert (S:keys off lenval u).
 { split;[apply L;[discriminate|exact A]|apply (L nkey (V (saturated lenval)));[discriminate|exact B]]. }
 pose proof (CopyPrefix.billed Q usebase p off lenval x w i k _ budget r h
   M C T ltac:(rewrite U;exact I) B1 S Y1 W0 X H K V0 G J) as R.
 unfold obtained in *;rewrite O;exact R.
Qed.
Theorem effect Q usebase p s budget r t:MemoryDebit.safe Q->proper s->Trap.relevant r->
 has_level (with_guard Q) Open budget (image s)->sourced usebase s->
 run (initial usebase p) s r t->obtained Q budget p r t.
Proof.
 intros M P T I D E.
 destruct (exposed _ _ sat _ _ _ _ _ (SafeCall.known sat eq_refl) P T E) as (vs&v&u&h&F&G&_&Y&->).
 cbn [OPT_MMAP] in F;destruct (eval s (ref count)) as [lenval|] eqn:Z;[|discriminate F];injection F as <-.
 pose proof (SatWord.computed _ _ _ _ G) as ->.
 pose proof (SafeCall.silent sat _ _ _ _ eq_refl P G) as U.
 set (s1:=Meter.later s nkey (V (saturated lenval)) u) in *.
 pose proof (from_end _ _ _ _ _ P G) as C.
 destruct (exposed _ _ RoundBytes.words _ _ s1 _ _ (SafeCall.known RoundBytes.words eq_refl) C T Y)
   as (vs1&v1&u1&h1&F1&G1&_&J&->).
 change (Some [V (saturated lenval)]=Some vs1) in F1;injection F1 as <-.
 destruct (RoundBytes.count _ _ _ _ C G1) as (w&->&B).
 pose proof (SafeCall.silent RoundBytes.words _ _ _ _ eq_refl C G1) as U1.
 set (s2:=Meter.later s1 wkey (V w) u1) in *.
 pose proof (from_end _ _ _ _ _ C G1) as C1.
 assert (A:exists off,CellVars.data s2 src off).
 { destruct (binding_run _ _ _ _ _ s2 _ _ C1 J) as (j&z&(vs2&F2&_)&_).
   cbn [OPT_MMAP] in F2. destruct (eval s2 (ref src)) as [off|] eqn:A;[exists off;exact A|discriminate F2]. }
 destruct A as (off&A).
 unfold obtained;change (obtained Q budget p r h1).
 refine (run_quote Q usebase p off lenval w s2 budget r h1 M C1 T _ _ _ (WordData.local _ _ _) B _ J).
 - change (has_level (with_guard Q) Open budget (image u1));rewrite <-U1;change (has_level (with_guard Q) Open budget (image u));rewrite <-U;exact I.
 - intros H;apply (CellVars.later s1 u1);[discriminate|apply (CellVars.later s u);[discriminate|apply D,H]].
 - split;[exact A|apply (CellVars.later s1 u1);[discriminate|apply WordData.local]].
 - unfold s2,Meter.later;apply CellVars.other;[discriminate|].
   change (CellVars.data s1 count lenval). unfold s1,Meter.later;apply CellVars.other;[discriminate|exact Z].
Qed.
