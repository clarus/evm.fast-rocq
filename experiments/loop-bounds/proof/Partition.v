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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect.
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

Definition line := HeapRoom.high.
Definition frame := strlit "frame_mem_ptr".
Definition pool s :=
 (exists a, HeapExact.heap s a /\ w2n a<=line /\ w2n a mod 8=0) /\
 (forall f:word 64,ptr (image s) frame f->line<=w2n f).
Definition old s b := line<=w2n b /\ exists a,cursor s a /\ w2n a<=w2n b.
Definition stable s t := pool t /\ same s t /\ forall b,old s b->memory t b=memory s b.
Definition floor s t := globals t=globals s /\ forall b,line<=w2n b->memory t b=memory s b.
Definition room a len := w2n a+len<=line /\ w2n a mod 8=0.
Definition fits a len := w2n a+len<=line.
Lemma bounded : line+256<2^64.
Proof. unfold line,HeapRoom.high;lia. Qed.
Lemma same_pool s t : globals t=globals s ->pool s->pool t.
Proof.
 intros M. unfold pool,HeapExact.heap,ScratchArena.here,ptr,image;cbn [FrameFields.reg]. rewrite M;auto.
Qed.
Lemma id s : pool s->stable s s.
Proof. intro H;split;[exact H|split;[reflexivity|intros;reflexivity]]. Qed.
Lemma old_kept s t b : same s t->old s b->old t b.
Proof.
 intros U [A [a [H K]]]. split;[exact A|exists a;split;[unfold cursor;rewrite U;assumption|assumption]].
Qed.
Lemma chain s t u : stable s t->stable t u->stable s u.
Proof.
 intros [P [X T]] [Q [Y U]]. split;[exact Q|split;[unfold same in *;congruence|]].
 intros b B. rewrite (U _ (old_kept _ _ _ X B));exact (T _ B).
Qed.
Lemma flat s t : pool s->floor s t->stable s t.
Proof.
 intros P [G A]. split;[exact (same_pool _ _ G P)|split;[unfold same;rewrite G;reflexivity|]].
 intros b B;apply A;exact (proj1 B).
Qed.
Lemma from_neutral s t : pool s->neutral (image s) (image t)->stable s t.
Proof.
 intros P (M&H&E).
 assert (G:globals t=globals s).
 { apply fmap_ext. intro key. destruct (decide (key=Spine.arena)) as [->|N];[exact E|exact (M _ N)]. }
 split;[exact (same_pool _ _ G P)|split;[exact E|]].
 intros b [_ [a [A B]]]. exact (H _ A _ B).
Qed.
Lemma read f vs s v t : HeapTest.marked BorrowReturn.readers f=true->proper s->pool s ->
 from s f vs (Some (panSem.Return v)) t->stable s t.
Proof. intros M C P E. apply from_neutral;[exact P|exact (BorrowReturn.plain _ M _ _ _ _ C E)]. Qed.
Lemma alloc s w v t : proper s->pool s->
 from s HeapExact.addr [V w] (Some (panSem.Return v)) t ->
 exists a,v=V a /\ room a (w2n w) /\ stable s t.
Proof.
 intros C [[a [A [X V0]]] F] E.
 pose proof E as (p&l&ret0&L&G&_). unfold lookup_code,HeapExact.addr in L.
 rewrite PolyCode.code_alloc in L. cbn [binding guestFn_alloc] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J K Z;subst p l ret0.
 match type of G with run _ ?g _ _ =>
 destruct (proj2 (HeapAddress.alloc g a w C A eq_refl _ _ (proj1 G))) as (b&B&->&_&U&Y) end.
 change (HeapExact.heap s b) in B. pose proof (HeapExact.unique _ _ _ A B) as E0;subst a.
 rewrite <- (WordData.id_n w) in E. destruct (HeapExact.spec _ _ _ _ C E) as (d&H&_&N&O&M).
 pose proof (HeapExact.unique _ _ _ B H) as R0;subst d. unfold HeapExact.next in N,O.
 rewrite WordData.id_n in N,O.
 exists b;split;[reflexivity|split].
 - unfold room. pose proof (HeapRoom.bounds _ _ X Y);unfold line in *;auto;lia.
 - split.
   + split.
     * exists (HeapRoom.rounded b w). split;[exact N|split;[exact U|]].
       unfold HeapRoom.rounded. rewrite w2n_align. change (2^3) with 8;lia.
     * intros y T. apply F. unfold ptr in *;cbn [image FrameFields.reg] in T.
       rewrite O,FLOOKUP_UPDATE in T. destruct (decide _);[discriminate|exact T].
   + split;[unfold same;rewrite O,FLOOKUP_UPDATE;destruct (decide _);[discriminate|reflexivity]|].
     intros;rewrite M;reflexivity.
Qed.
