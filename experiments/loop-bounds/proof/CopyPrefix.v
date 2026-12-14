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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord RoundBytes Quote QuoteTail QuoteEnd QuoteRead ChargeGas GradeTable CapacityRaise GradeRules GradeInvoke Expansion MemoryRule MemoryDebit MemoryBill SatBill LoadTemp StackMap ExpChecked BasicGas GradeCheck IssueCharge Store256 StoreBytes SwapRule MemoryWrite StoreOpcode EndFrame EndOpcode .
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

Definition src:=strlit "mstart".
Definition count:=QuoteRead.count.
Definition nkey:=strlit "n".
Definition wkey:=strlit "w".
Definition basekey:=strlit "base".
Definition costkey:=strlit "cost".
Definition sourced usebase s:=usebase=true->has basekey (W 3) s.
Definition per_word usebase:=Op Add [if usebase then ref basekey else lit 3;Panop Mul [lit 3;ref wkey]].
Definition price w:=word_add (W 3) (word_mul (W 3) w).
Lemma read usebase s w:sourced usebase s->has wkey w s->gives s (per_word usebase) (price w).
Proof.
 intros M A. apply WordData.add;[destruct usebase;[apply var,M;reflexivity|reflexivity]|].
 unfold gives. cbn [eval lit ref OPT_MMAP]. unfold has in A;rewrite A;reflexivity.
Qed.
Lemma numeric w:w2n w<2^59->0<w2n (price w).
Proof.
 intros H. unfold price,word_add,word_mul,W. rewrite !w2n_n2w.
 change (dimword 64) with (2^64). repeat rewrite N.mod_small by lia;lia.
Qed.
Definition initial usebase p:=DecCall nkey One SatWord.sat [ref count]
 (DecCall wkey One RoundBytes.words [ref nkey]
 (DecCall keyx (Comb [One;One]) Quote.total [ref src;ref count]
 (DecCall costkey One Saturating.add [per_word usebase;MemoryBill.price]
 (Seq (issue GradeTable.charge [ref costkey]) p)))).
Definition keys off lenval s:=CellVars.data s src off /\ has nkey (saturated lenval) s.
Definition locals_ok off lenval k s:=keys off lenval s /\ exists x,CellVars.data s keyx (pair x (W k)).
Definition obtained Q budget p r t:=stopped Q budget r (image t) \/
 exists u h off lenval i k,proper u /\ locals_ok off lenval k u /\ sized (image u) i /\
 has_level (with_guard Q) Charged budget (image u) /\ round_ok i k /\ k<2^64 /\ cover (i+k) off lenval /\
 run p u r h /\ image t=image h.
Lemma billed Q usebase p off lenval x w i k s budget r t:
 MemoryDebit.safe Q->proper s->Trap.relevant r->has_level (with_guard Q) Open budget (image s)->
 sourced usebase s->keys off lenval s->has wkey w s->w2n w<2^59->
 CellVars.data s keyx (pair x (W k))->sized (image s) i->round_ok i k->k<2^64->
 (x<>W ReachGuard.last->cover (i+k) off lenval)->
 run (DecCall costkey One Saturating.add [per_word usebase;MemoryBill.price]
 (Seq (issue GradeTable.charge [ref costkey]) p)) s r t->obtained Q budget p r t.
Proof.
 intros M P T I D [A B] Y W0 Z H K U L E.
 destruct (exposed _ _ Saturating.add _ _ _ _ _ (SafeCall.known Saturating.add eq_refl) P T E)
   as (vs&v&u&h&F&G&_&J&->).
 cbn [OPT_MMAP] in F;rewrite (read _ _ _ D Y),(proj1 (fields _ _ _ Z)) in F;injection F as <-.
 destruct (Saturating.added _ _ _ _ _ G) as [V0 J0];injection V0 as ->.
 set (g:=Meter.later s costkey (V (Saturating.clamp (price w) x)) u) in *.
 assert (G1:image g=image s) by exact J0.
 assert (Z1:locals_ok off lenval k g).
 { split;[split|exists x].
   - unfold g,Meter.later;apply CellVars.other;[discriminate|exact A].
   - apply (CellVars.later s u);[discriminate|exact B].
   - unfold g,Meter.later;apply CellVars.other;[discriminate|exact Z]. }
 assert (X:can_weaken (cost (Saturating.clamp (price w) x)) Charged=true)
   by (rewrite SatBill.positive by (apply numeric,W0);reflexivity).
 pose proof (from_end _ _ _ _ _ P G) as C.
 assert (Y1:has costkey (Saturating.clamp (price w) x) g) by apply WordData.local.
 destruct (Unpack.separate _ _ _ _ _ J) as [[W F1]|(u1&F1&J1)];
 destruct (MemoryDebit.debit Q g _ budget _ _ _ i x Charged M C ltac:(rewrite G1;exact I) ltac:(rewrite G1;exact H)
    (SatBill.pays _ _) X (var _ _ _ Y1) F1) as [(R&B1&S&N0&O)|J2];
 [contradiction|left;exact J2| |contradiction (proj1 J2 eq_refl)].
 right;exists u1,h,off,lenval,i,k.
 split;[exact (outcome_ok _ g _ _ C F1)|split].
 - unfold locals_ok,keys,has,CellVars.data;rewrite O;exact Z1.
 - split;[exact S|split;[exact B1|split;[exact K|split;[exact U|split;[exact (L N0)|auto]]]]].
Qed.
