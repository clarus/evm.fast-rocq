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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Syntax HeapFlow HeapTest Protected ScratchForty HeaderReturn HeapRoom HeapAddress BlockCode.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule PoolFacts PoolFlow PoolCall PoolAtoms PoolCheck LowerWrite BorrowMark PoolStart PoolPrefix PoolGate PoolBlock PoolGrow.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
From InitE.InitE Require Import Parameters.
Import FrameFields Completion Unpack WordData.
Implicit Types (key otherkey:varname) (ks:list varname) (wide:bool*N) (e:exp 64) (i j k:N) (f:funname).
Import PoolRule.
Implicit Types (xs:list (exp 64)) (vs:list (v 64)) (kind:varkind).
Import PoolFacts.

Import PoolCheck.

Import PoolPrefix.
Import PoolGate.
Import PoolBlock.
Import PoolGrow.

Definition mark :=strlit "m".
Definition frame_code :=routine guestFn_frame_mem_release.
Definition scratch_code :=routine guestFn_scratch_release.
Definition release key :=Seq (Assign Global key (ref mark)) (panLang.Return (lit 0)).
Definition restored :=forall s a b w,ptr (image s) frame a->Spine.cursor s b->edges a b->has mark w s->
 (live frame_code s ->edges w b) /\ (live scratch_code s ->edges a w).

Lemma frame_ok wide s r t w : (fst wide=true->restored)->live frame_code s->inv wide s->has mark w s->
 run frame_code s r t->inv wide t.
Proof.
 intros M U J W E. split.
 - exact (still wide _ _ (PoolBlock.set frame (ref mark) (lit 0) ltac:(discriminate) s r t (Seen.ok _ _ U) E) (proj1 J)).
 - intro X. destruct (proj2 J X) as (a&b&A&B&H).
   exact (set_frame s t a b w B A (proj1 (M X _ _ _ _ A B H W) U)
      (write s frame (ref mark) (lit 0) _ _ _ W E)).
Qed.
Lemma scratch_ok wide s r t w : (fst wide=true->restored)->live scratch_code s->inv wide s->has mark w s->
 run scratch_code s r t->inv wide t.
Proof.
 intros M U J W E. split.
 - exact (still wide _ _ (PoolBlock.set arena (ref mark) (lit 0) ltac:(discriminate) s r t (Seen.ok _ _ U) E) (proj1 J)).
 - intro X. destruct (proj2 J X) as (a&b&A&B&H).
   exact (set_scratch s t a b w A B (proj2 (M X _ _ _ _ A B H W) U)
      (write s arena (ref mark) (lit 0) _ _ _ W E)).
Qed.
Lemma saved wide s r t :inv wide s->run (routine guestFn_heap_mark) s r t->effect wide save r t.
Proof.
 intros J E. pose proof (proj1 J) as (w&A&K).
 destruct (LoopCases.ret _ _ _ _ _ (A:gives s (Var Global heap) w) E) as [-> ->].
 split;[exact J|]. intros _ v X;injection X as <-;exists w;auto.
Qed.
Lemma release_heap wide s r t w :inv wide s->good_ptr wide w->has mark w s->
 run (routine guestFn_heap_release) s r t->inv wide t.
Proof. intros J K A E;exact (set_heap _ _ w _ J K (write s heap (ref mark) (lit 0) _ _ _ A E)). Qed.
