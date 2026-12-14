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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice HeaderReturn HeapRoom HeapAddress LastDigit Triple.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk Slices Uncompact ResolveStep DecodeStack.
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
Implicit Types (m n:StoreMap).
Import FrameFields WordData.
Implicit Types (e:exp 64) (i j k:N).
Import FrameFields Completion Unpack WordData.
Implicit Types (key otherkey:varname) (stk l:list (word 64)) (fuel:nat).
Import Spine.
Import SpineAlloc.
Import SpineWrite.
Implicit Types (ks:list varname) (strict:bool).
Import SpineStep.
Import SpineFlow.
Import SpinePush.
Import SpineLoop.
Import SpineBound.
Import TrieSilence.
Import FrameFields Completion Unpack WordData Spine.
Implicit Types (g worldB:World) (f:funname) (R:WorldFlow.relation).
Import Borrow Spine SpineWrite.
Import Borrow Spine SpineWrite WordData.
Import BorrowWrite Borrow.
Import BorrowPush.
Import BorrowStep.
Import BorrowLoop.
Import BorrowMark.
Import Borrow FrameFields Completion Unpack WordData Spine SpineWrite.
Implicit Types (len low off:N).
Import Partition.
Import Partition.
Implicit Types (keys:list varname).
Import Partition LowerWrite.
Import Partition.
Import Terminal.
Import Parsing.
Import ArrayWalk.
Implicit Types (cost bound height:N).
Import DecodeStack.

Definition ready s a t := globals t=globals s /\
 (forall w,w2n a+88<=w2n w->memory t w=memory s w) /\ exists cost,headroom (memory t) a cost.
Definition packed key s a m p :=
 forall u v t,proper u->locals u=locals s->memory u=m->has key a s->
 run p u (Some (panSem.Return v)) t ->
 v=pair (W 1) a /\ (mapped a->ready u a t).
Lemma index_write key s a m i e w p :
 i<88-> (forall u,locals u=locals s->gives u e w)->
 packed key s a ((plus a i=+Word w) m) p->
 packed key s a m (Seq (put key i e) p).
Proof.
 intros I X R u v t C L B H E. destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (h&G&J).
 pose proof (CellVars.read_set s u _ _ H L) as Y.
 destruct (SpineWrite.store key i e u a w _ h C Y (X _ L) G) as [_ [_ [Q [_ T]]]].
 destruct (R h v t (outcome_ok _ _ _ _ C G) (eq_trans Q L) ltac:(rewrite T,B;reflexivity) H J) as [V0 K].
 split;[exact V0|intro M]. destruct (K M) as [D [P U]].
 destruct (BorrowWrite.field_saved key i u a e w h 88 I ltac:(unfold mapped,Mapped.hi in M;lia) Y (X _ L) G) as [F [_ A]].
 split;[congruence|split;[intros b Z;rewrite (P _ Z);apply A;right;assumption|assumption]].
Qed.
Definition finish key := panLang.Return (panLang.RStruct [lit 1;ref key]).
Lemma last key s a m : (mapped a->exists cost,headroom m a cost)->packed key s a m (finish key).
Proof.
 intros D u v t C L B H E.
 assert (Y:eval u (panLang.RStruct [lit 1;ref key])=Some (pair (W 1) a)).
 { cbn [eval OPT_MMAP lit ref]. rewrite L,H;reflexivity. }
 destruct (LoopCases.ret _ _ _ _ _ Y E) as [F ->]. injection F as <-.
 split;[reflexivity|intros M;split;[reflexivity|split;[intros;reflexivity|]]].
 change (exists cost,headroom (memory u) a cost);rewrite B;auto.
Qed.
Definition load key p := DecCall key One SpineAlloc.alloc [lit 88] p.
Lemma assemble s v t key p : proper s->pool s->
 (forall a u,packed key (Meter.later s key (V a) u) a (memory u) p)->
 run (load key p) s (Some (panSem.Return v)) t->decoded s v t.
Proof.
 intros C P R E. destruct (Terminal.returned _ _ _ _ _ _ _ _ C E) as (vs&y&u&h&F&G&Y&J&->).
 injection F as <-. destruct (Fence.reserve s _ _ 88 C P G) as (a&->&A&B&K&Q&T).
 set (g:=Meter.later s key (V a) u) in *.
 destruct (R a u g _ h (from_end s _ _ _ _ C G) eq_refl eq_refl (WordData.local _ _ _) J) as [-> L].
 right;exists a;split;[reflexivity|intro M]. destruct (L M) as (O&W&X). destruct (T M ltac:(unfold pitch;lia)) as [_ [_ [_ [[b [D U]] Z]]]].
 split;[|exact X]. change (Fence.scratch 88 s a h).
 split;[exact (same_pool g h O K)|split;[unfold cursor;rewrite O;exact A|split;[exact B|split]]].
 - exists b;auto.
 - intros w H0. rewrite <- (Z w H0). apply W. destruct H0 as [_ [d [H0 I]]].
   unfold cursor in D,H0;rewrite D in H0;injection H0 as <-;lia.
Qed.
Lemma away m a i j w : mapped a->i<88->j<88->i<>j->
 ((plus a i=+Word w) m) (plus a j)=m (plus a j).
Proof.
 intros M I J K. unfold UPDATE;destruct (decide _);[pose proof (different _ _ _ M I J K);congruence|reflexivity].
Qed.
Lemma at_slot m a i w : ((plus a i=+Word w) m) (plus a i)=Word w.
Proof. unfold UPDATE;destruct (decide _);congruence. Qed.
