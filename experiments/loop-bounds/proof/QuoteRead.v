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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord RoundBytes Quote QuoteTail QuoteEnd .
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

Definition src :=strlit "start".
Definition count :=strlit "size".
Definition empty :=strlit "z".
Lemma prepare s t f v i off lenval :proper s->current (image s) f i->
 CellVars.data s src off->CellVars.data s count lenval->
 run digits s (Some (panSem.Return v)) t->spec i off lenval v.
Proof.
 intros P D A B E.
 destruct (Terminal.returned _ _ _ _ _ s _ _ P E) as (vs&v1&u&h&R&F&_&J&->).
 change (OPT_MMAP (eval s) [ref src]=Some vs) in R;cbn [OPT_MMAP] in R;rewrite (CellVars.field _ _ _ A) in R;injection R as <-.
 pose proof (SatWord.computed _ _ _ _ F) as ->.
 pose proof (SafeCall.silent sat _ _ _ _ eq_refl P F) as M.
 set (s1:=Meter.later s (strlit "s") (V (saturated off)) u) in *.
 pose proof (from_end _ _ _ _ _ P F) as C.
 assert (Y:CellVars.data s1 count lenval).
 { unfold s1,Meter.later;apply CellVars.other;[discriminate|exact B]. }
 destruct (Terminal.returned _ _ _ _ _ s1 _ _ C J) as (vs2&v2&u2&h2&R2&F2&_&J2&->).
 change (OPT_MMAP (eval s1) [ref count]=Some vs2) in R2;cbn [OPT_MMAP] in R2;rewrite (CellVars.field _ _ _ Y) in R2;injection R2 as <-.
 pose proof (SatWord.computed _ _ _ _ F2) as ->.
 pose proof (SafeCall.silent sat _ _ _ _ eq_refl C F2) as M2.
 set (s2:=Meter.later s1 (strlit "n") (V (saturated lenval)) u2) in *.
 refine (QuoteEnd.known s2 _ f _ i off lenval (from_end _ _ _ _ _ C F2) _ _ (WordData.local _ _ _) J2).
 - change (current (image u2) f i). rewrite <- M2;change (current (image u) f i);rewrite <-M;assumption.
 - apply (CellVars.later s1 u2);[discriminate|apply WordData.local].
Qed.
Lemma priced s t f v i off lenval :proper s->current (image s) f i->
 CellVars.data s src off->CellVars.data s count lenval->
 run Quote.body s (Some (panSem.Return v)) t->spec i off lenval v.
Proof.
 intros P D A B E.
 destruct (Terminal.returned _ _ _ _ _ s _ _ P E) as (vs&v1&u&h&R&F&V0&J&->).
 change (OPT_MMAP (eval s) [ref count]=Some vs) in R;cbn [OPT_MMAP] in R;rewrite (CellVars.field _ _ _ B) in R;injection R as <-.
 destruct (SatWord.shape _ V0) as (x&->).
 pose proof (SafeCall.silent iz _ _ _ _ eq_refl P F) as M.
 pose proof (from_end _ _ _ _ _ P F) as C.
 set (s1:=Meter.later s empty (V x) u) in *.
 destruct (Unpack.separate _ _ _ _ _ J) as [[W0 H]|(u1&H&G)].
 - destruct (FrameFields.nonzero_case _ _ _ _ _ _ H) as [[_ K]|(w&X&L&Y)].
   + contradiction (W0 (proj1 (LoopCases.skip _ _ _ K))).
   + change (Some (V x)=Some (V w)) in X. injection X as <-.
     exact (flat_ok _ _ _ i off lenval (or_introl (SatWord.is_zero _ _ _ _ F L)) Y).
 - destruct (FrameFields.fork _ _ _ _ _ _ H) as (w&_&U);destruct (negb _).
   + destruct (Unpack.leave _ _ _ _ U) as (z&_&T&_);discriminate T.
   + destruct (LoopCases.skip _ _ _ U) as [_ ->].
     refine (prepare s1 _ f _ i off lenval C _ _ _ G).
     * change (current (image u) f i);rewrite <-M;assumption.
     * unfold s1,Meter.later;apply CellVars.other;[discriminate|exact A].
     * unfold s1,Meter.later;apply CellVars.other;[discriminate|exact B].
Qed.
Theorem cost s t f v i off lenval :proper s->current (image s) f i->
 from s Quote.total [off;lenval] (Some (panSem.Return v)) t->spec i off lenval v.
Proof.
 intros P D (p&l&ret0&A&F&_). unfold lookup_code,Quote.total in A;rewrite code_extend_memory_cost1 in A.
 cbn [binding guestFn_extend_memory_cost1] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as V1 U Z;subst p l ret0.
 match type of F with run _ ?g _ _=>exact (priced g _ _ _ _ off lenval P D eq_refl eq_refl F) end.
Qed.
