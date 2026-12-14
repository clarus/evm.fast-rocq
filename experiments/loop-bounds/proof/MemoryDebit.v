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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord RoundBytes Quote QuoteTail QuoteEnd QuoteRead ChargeGas GradeTable CapacityRaise GradeRules GradeInvoke Expansion MemoryRule .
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

Definition held m off lenval:=forall a,ptr m ev a->cover (length m a) off lenval.
Definition safe Q:=rules Q /\ CoreWrites.allowed Q.
Lemma unchanged m a i x y:sized m i->ptr m ev a->sized (ChargeGas.charged m a x y) i.
Proof.
 intros M A b B. change (ptr m ev b) in B.
 assert (b=a) by (unfold ptr in A,B;rewrite A in B;injection B;auto). subst b.
 unfold length,ChargeGas.charged. rewrite !FrameStore.elsewhere by lia. exact (M _ A).
Qed.
Lemma passed Q s t x i (b:N) fee l v:safe Q->proper s->has_level (with_guard Q) Open b (image s)->
 sized (image s) i->w2n fee<=w2n x->can_weaken (cost x) l=true->
 from s GradeTable.charge [V x] (Some (panSem.Return v)) t->
 has_level (with_guard Q) l b (image t) /\ sized (image t) i /\ fee<>W ReachGuard.last.
Proof.
 intros [M A] P I D H K F.
 pose proof (Grade.call _ Open _ _ _ _ _ _ _ _ (CoreWrites.checks _ A x) eq_refl P I F) as N0.
 split;[exact (Grade.imply _ _ _ _ _ K N0)|].
 destruct I as (cost0&(f&fs&C&J&->)&_&R).
 destruct (M _ _ _ C J R) as (base&roof&j&n&L&_&T&_).
 pose proof (ChargeGas.effect s _ _ _ _ (proj1 (proj1 C)) F) as W0.
 inversion W0;subst. split.
 - assert (E:image t=ChargeGas.charged (image s) (exec f) x y) by (unfold ChargeGas.charged,write,image;cbn [mem reg];f_equal;[symmetry;exact H1|symmetry;exact H3]).
   rewrite E. exact (unchanged _ _ _ x y D (proj1 (proj1 C))).
 - intros ->. rewrite natural in H by (unfold ReachGuard.last;lia);lia.
Qed.
Lemma debit Q s t (b:N) r e x i fee l:safe Q->proper s->has_level (with_guard Q) Open b (image s)->
 sized (image s) i->w2n fee<=w2n x->can_weaken (cost x) l=true->gives s e x->
 run (issue GradeTable.charge [e]) s r t->
 (r=None /\ has_level (with_guard Q) l b (image t) /\ sized (image t) i /\ fee<>W ReachGuard.last /\ locals t=locals s) \/
 (r<>None /\ forall tgt final,post (with_guard Q) tgt final b r (image t)).
Proof.
 intros M P I D H K X E.
 destruct (Unpack.direct (Some None) _ _ _ _ _ P E) as (u&z&(vs&F&A)&T).
 cbn [OPT_MMAP] in F;unfold gives in X;rewrite X in F;injection F as <-.
 destruct T as [(v&->&[-> ->])|(Y&<-&->)].
 - destruct (passed _ _ _ _ _ _ _ _ _ M P I D H K A) as (U&B&L).
   left;repeat split;try assumption;try reflexivity.
 - right. pose proof (Grade.call _ Open _ _ _ _ _ _ _ _ (CoreWrites.checks _ (proj2 M) x) eq_refl P I A) as N0.
   destruct r as [[]|];try contradiction;split;[discriminate|intros;exact N0|discriminate|intros;exact N0].
Qed.
Lemma quiet: NoEvmErr.safe ExpandCode.expand.
Proof. apply NoEvmErr.pool;vm_cast_no_check (eq_refl true). Qed.
Lemma expanded Q s t (b:N) e k i off lenval l:rules Q->proper s->(l=Open \/ l=Charged)->
 has_level (with_guard Q) l b (image s)->sized (image s) i->round_ok i k->k<2^64->cover (i+k) off lenval->
 gives s e (W k)->run (issue ExpandCode.expand [e]) s None t->
 has_level (with_guard Q) l b (image t) /\ held (image t) off lenval /\ locals t=locals s.
Proof.
 intros M P K (n&(f&fs&C&J&->)&R) D X B U A E.
 destruct (FrameCall.regular _ _ _ _ P E) as (vs&u&F&(v&T)&->).
 cbn [OPT_MMAP] in F;unfold gives in A;rewrite A in F;injection F as <-.
 assert (Y:ready (image s)) by (destruct K as [-> | ->];exact (proj2 R)).
 destruct (MemoryRule.expansion _ s k v u _ _ _ M P C J Y D X B T) as ((C1&R1&V0)&Q1&Z).
 split;[exists (FrameChain.total (image u) (f::fs));split|].
 - exists f,fs;split;[exact C1|split;[exact Q1|reflexivity]].
 - rewrite V0;destruct K as [-> | ->];split;[exact (proj1 R)|exact R1|exact (proj1 R)|exact R1].
 - split;[|reflexivity]. intros a G;change (cover (length (image u) a) off lenval);rewrite (Z _ G);exact U.
Qed.
