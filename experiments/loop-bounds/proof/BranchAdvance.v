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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk Slices Uncompact ResolveStep DecodeStack PackRecord PackFields Leaves DecodePath DecodeCredit DecodePush Columns DecodeResolve DecodePop DecodeClose.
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
Import PackRecord.
Import PackFields.

Import DecodeCredit.

Import Columns.
Import DecodePop.


Definition ix := strlit "i".
Definition credit0 s i height :=credit s (3*(16-i)+height) 0.
Definition repeat := Seq (put top 32 (ref ix))
 (Seq (Assign Local slot (ref ix)) (Assign Local mode (lit 2))).
Definition select p := If (Cmp Less (ref ix) (lit 16)) repeat p.
Definition action p := Seq (Assign Local ix (Op Add [ref ix;lit 1])) (select p).
Lemma again s t a b d i height :proper s->pool s->node s a b d i height->
 has top a s->has ix (W (i+1)) s->i+1<16->run repeat s None t->paid (credit0 s i height) t.
Proof.
 intros C P L A X I E. destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (h&G&J).
 destruct (node_change s h a b d i height (W (i+1)) 32 (ref ix) L C P ltac:(lia) A X G) as (Q&F&H&K).
 specialize (K (i+1) I eq_refl).
 pose proof (LoopCases.sequence _ _ _ _ _ _ _ (var _ _ _ (CellVars.read_set s h _ _ X F)) J) as Y.
 destruct (LoopCases.set _ _ _ _ _ _ (lit_ok _ 2) Y) as [_ ->].
 right;exists a,(3*(16-(i+1))+height),2;split;[split;[exact Q|split;[exact (node_pile _ _ _ _ _ _ K)|split]]|].
 - do 2 (apply FrameFields.other;[discriminate|]);exact (CellVars.read_set s h _ _ A F).
 - split;[apply WordData.local|right;right;split;[reflexivity|exact (proj1 (proj1 L))]].
 - change (credit h (3*(16-(i+1))+height) 2<credit0 s i height).
   rewrite (coins s h _ _ H);unfold credit0,credit;lia.
Qed.
Definition final p :=
 forall s t a b d height bound,proper s->pool s->base s a b height->has top a s->has mode (W 0) s->
 has br d s->fits d 176->credit s height 0<bound->run p s None t->paid bound t.
Lemma end_ok e args (f g j0 k0 h0:exp 64) xs :
 final (DecodeClose.finish e args f g j0 k0 h0 xs).
Proof. intros s t a b d height bound. exact (DecodeClose.finish_ok s t a b d height bound e args f g j0 k0 h0 xs). Qed.
Lemma decision s t a b d i height p :final p->proper s->pool s->node s a b d i height->
 has top a s->has mode (W 0) s->has br d s->has ix (W (i+1)) s->
 run (select p) s None t->paid (credit0 s i height) t.
Proof.
 intros F C P L A X D Y E.
 pose proof (Unpack.choice _ _ _ _ _ _ _ (WordData.compare s Less _ _ _ _ (var _ _ _ Y) (lit_ok s 16)) E) as J.
 pose proof (proj2 (proj2 (proj2 (proj2 (proj2 L))))) as I.
 destruct (word_cmp Less (W (i+1)) (W 16)) eqn:B.
 - refine (again _ _ a b d _ _ C P L A Y _ J).
   assert (N:i+1<>16) by (intro H;rewrite H in B;discriminate B). lia.
 - refine (F s t a b d height _ C P (proj1 L) A X D (proj1 (proj2 (proj2 (proj2 L)))) _ J).
   unfold credit0,credit;lia.
Qed.
Lemma advance s t a b d i height p :final p->proper s->pool s->node s a b d i height->
 has top a s->has mode (W 0) s->has br d s->has ix (W i) s->
 run (action p) s None t->paid (credit0 s i height) t.
Proof.
 intros F C P L A X D Y E.
 pose proof (LoopCases.sequence _ _ _ _ _ _ _ (add_n _ _ _ _ _ (var _ _ _ Y) (lit_ok s 1)) E) as J.
 refine (decision (set_var ix (V (W (i+1))) s) t a b d i height p F C P L _ _ _ (WordData.local _ _ _) J);
 apply FrameFields.other;[discriminate|exact A|discriminate|exact X|discriminate|exact D].
Qed.
