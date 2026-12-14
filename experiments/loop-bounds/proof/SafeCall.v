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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow Triple HeapRoom ScratchArena .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData.
Implicit Types (c d x y:word 64).

Import asm panLang WordData FrameFields FrameCall PaintCode PaintLoop.
Implicit Types (base:word 64) (width len i j k n:N).
Import CopySlice.
Import CopySlice FrameFields WordData.
Implicit Types (f:funname) (key:varname) (e:exp 64).

Definition callset:=[(strlit "heap_mark");(strlit "alloc");(strlit "heap_release");(strlit "buffer_read");(strlit "u256_from_be");(strlit "sat_word");(strlit "words_of");(strlit "extend_memory_cost1");(strlit "add_sat");(strlit "frame_mem_alloc");(strlit "memzero");(strlit "memcpy");(strlit "u256_to_be32");(strlit "st_be32");(strlit "st_be64")].
Lemma all :List.forallb NoEvmErr.table callset=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma known f:HeapTest.marked callset f=true->NoEvmErr.safe f.
Proof.
 intros M. apply NoEvmErr.pool. apply (proj1 (List.forallb_forall NoEvmErr.table callset) all).
 unfold HeapTest.marked in M. apply List.existsb_exists in M as (x&H&K).
 apply bool_decide_spec in K;subst;assumption.
Qed.
Lemma exposed key sh f args p s r t :NoEvmErr.safe f->proper s->Trap.relevant r->
 run (DecCall key sh f args p) s r t ->
 exists vs (y:panSem.v 64) u h,OPT_MMAP (eval s) args=Some vs /\ from s f vs (Some (panSem.Return y)) u /\ shape_of y=sh /\
 run p (Meter.later s key y u) r h /\ t=restore key s h.
Proof.
 intros S C T E. destruct (binding_run _ _ _ _ _ _ _ _ C E)
   as (u&z&(vs&F&A)&[(x&h&->&Y&B&->)|(X&J&_)]).
 - exists vs,x,u,h;auto.
 - subst z. destruct (NoEvmErr.returns_only _ _ _ _ _ S C T A) as (v&->);contradiction.
Qed.
Lemma prefix f args p s r t :NoEvmErr.safe f->proper s->Trap.relevant r->
 run (Seq (FrameCode.issue f args) p) s r t->
 exists h,run (FrameCode.issue f args) s None h /\ run p h r t.
Proof.
 intros A C T E. destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|H];[|exact H].
 destruct (Unpack.direct (Some None) _ _ _ _ _ C Y) as (u&z&(vs&F&D)&[(x&->&[K _])|(B&<-&_)]).
 - contradiction.
 - destruct (NoEvmErr.returns_only _ _ _ _ _ A C T D) as (v&->);contradiction.
Qed.
Definition reads:=[(strlit "bswap64");(strlit "u256_from_be");(strlit "sat_word");(strlit "u256_is_zero");(strlit "u256_from_word");(strlit "add_sat");(strlit "ceil32");(strlit "words_of");(strlit "mul64x64");(strlit "memory_gas_cost");(strlit "extend_memory_cost1")].
Definition simple :=WorldFlow.extend WorldFlow.start reads.
Lemma reads_ok :WorldFlow.valid eq simple.
Proof.
 refine (WorldFlow.checked eq DigitsScope.order _ reads (WorldFlow.initial eq) _).
 vm_cast_no_check (eq_refl true).
Qed.
Lemma silent f vs s v t:HeapTest.marked simple f=true->proper s->
 from s f vs (Some (panSem.Return v)) t->image s=image t.
Proof.
 intros M A (p&l&ret0&F&E&_).
 exact (reads_ok _ M _ _ _ _ F (Meter.entry s l) _ _ A (proj1 E)).
Qed.
