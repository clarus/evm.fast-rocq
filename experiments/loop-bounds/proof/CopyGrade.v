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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord RoundBytes Quote QuoteTail QuoteEnd QuoteRead ChargeGas GradeTable CapacityRaise GradeRules GradeInvoke Expansion MemoryRule MemoryDebit MemoryBill SatBill LoadTemp StackMap ExpChecked BasicGas GradeCheck IssueCharge Store256 StoreBytes SwapRule MemoryWrite StoreOpcode EndFrame EndOpcode CopyPrefix CopyPayment BorrowWrite CopyTarget .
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

Lemma written Q usebase s t budget off lenval :MemoryWrite.guard Q->proper s->
 MemoryBill.paid Q Charged budget off lenval (image s)->keys off lenval s->
 saturated lenval<>W 0->run (write usebase) s None t->has_level (with_guard Q) Charged budget (image t).
Proof.
 intros (A&B&U) P [(c0&(f&fs&C&J&->)&Z&R) F] [D X] K E.
 destruct (B _ _ _ C J R) as (base&roof&i&n&L&_).
 destruct (BorrowWrite.after _ _ _ _ _ _ _ P E) as (v&u&h&(vs&V0&G)&_&Y&->).
 cbn [OPT_MMAP] in V0;rewrite (CellVars.field _ _ _ D) in V0;injection V0 as <-.
 pose proof (SatWord.computed _ _ _ _ G) as ->.
 pose proof (SafeCall.silent sat _ _ _ _ eq_refl P G) as T.
 set (g:=Meter.later s dest (V (saturated off)) u) in *.
 assert (M:image g=image s) by exact (eq_sym T).
 assert (K0:0<w2n (saturated lenval)).
 { destruct (w2n (saturated lenval)) eqn:W0;[|lia]. exfalso;apply K;rewrite <- (id_n (saturated lenval)),W0;reflexivity. }
 assert (H:in_bounds base i (word_add base (saturated off)) (w2n (saturated lenval))).
 { split;[exact (MemoryWrite.bound _ _ _ _ _ _ _ _ _ _ C L F (eq_sym (id_n _)) K0 (word_span _))|].
   pose proof (proj2 (proj2 (MemoryWrite.area _ _ _ _ _ _ _ L))) as S.
   specialize (F _ (proj1 (proj1 C)));rewrite (MemoryRule.value _ _ _ _ _ _ _ C L _ (proj1 (proj1 C))) in F.
   destruct F as [Y0|Y0];[contradiction|unfold extent in Y0;lia]. }
 destruct (both usebase f base i off lenval g h (from_end _ _ _ _ _ P G)
  ltac:(rewrite M;exact (proj1 (proj1 C))) ltac:(rewrite M;exact (MemoryLayout.address _ _ _ _ _ _ _ L))
  (WordData.local _ _ _) (CellVars.later s u dest nkey _ _ ltac:(discriminate) X) H Y) as [G1 [_ W1]].
 pose proof (MemoryWrite.after Q (image g) (image h) f fs base roof i n budget U) as O.
 rewrite M in O. unfold image in T;injection T as S1 N0.
 apply O;try assumption;[change (globals h=globals s);rewrite S1;exact G1|change (Buffer.limited base i (memory s) (memory h));rewrite N0;exact W1].
Qed.
Lemma noerr usebase:NoEvmErr.sound (If (nz (ref nkey)) (write usebase) Skip).
Proof.
 destruct usebase;apply (NoEvmErr.proof _ NoEvmErr.pool);vm_cast_no_check (eq_refl true).
Qed.
Lemma done Q usebase s t budget r off lenval:MemoryWrite.guard Q->proper s->Trap.relevant r->
 MemoryBill.paid Q Charged budget off lenval (image s)->keys off lenval s->
 run (tail usebase) s r t->post (with_guard Q) Charged Closed budget r (image t).
Proof.
 intros M P T I [D X] E. destruct (Unpack.separate _ _ _ _ _ E) as [[W0 F]|(u&G&J)].
 - assert (Z:Normally.check (If (nz (ref nkey)) (write usebase) Skip)=true) by (destruct usebase;reflexivity).
   destruct r as [[| | | |v|id v|u]|];try contradiction;try solve [exfalso;apply W0;exact (Normally.fall _ Z _ _ _ F Logic.I)].
   + exfalso;exact (proj1 (proj2 F) eq_refl).
   + exfalso;exact (proj2 (proj2 F) eq_refl).
   + cbn [Trap.relevant] in T;subst;exfalso;exact (noerr _ _ _ _ P F).
 - refine (SwapRule.pc_ok _ 1 (BasicGas.counter _ (proj1 (proj1 M))) _ _ _ _ (outcome_ok _ _ _ _ P G) _ J).
   destruct (FrameFields.nonzero_case _ _ _ _ _ _ G) as [[_ H]|(w&V0&B&K)].
   + destruct (LoopCases.skip _ _ _ H) as [_ ->];exact (proj1 I).
   + unfold gives in V0;rewrite (var _ _ _ X) in V0;injection V0 as <-.
     exact (written _ _ _ _ _ _ _ M P I (conj D X) B K).
Qed.
Lemma received Q usebase s budget r t off lenval i k:MemoryWrite.guard Q->proper s->Trap.relevant r->
 locals_ok off lenval k s->sized (image s) i->has_level (with_guard Q) Charged budget (image s)->
 round_ok i k->k<2^64->cover (i+k) off lenval->
 run (ready0 usebase) s r t->post (with_guard Q) Charged Closed budget r (image t).
Proof.
 intros M P T [X (x&Y)] S H K B F E.
 destruct (SafeCall.prefix _ _ _ _ _ _ MemoryDebit.quiet P T E) as (h&G&J).
 destruct (MemoryDebit.expanded _ _ _ _ _ _ _ _ _ _ (proj1 (proj2 M)) P (or_intror eq_refl) H S K B F
  (proj2 (fields _ _ _ Y)) G) as (I&A&Z).
 refine (done _ _ _ _ _ _ _ _ M (outcome_ok _ _ _ _ P G) T (conj I A) _ J).
 unfold keys,CellVars.data,has;rewrite Z;exact X.
Qed.
