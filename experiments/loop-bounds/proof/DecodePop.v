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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk Slices Uncompact ResolveStep DecodeStack PackRecord PackFields Leaves DecodePath DecodeCredit DecodePush Columns DecodeResolve.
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

Definition close key :=
 Seq (put key 8 (cell top 48)) (Seq (put key 16 (cell top 56))
 (Seq (Assign Local top (cell top 0)) (Assign Local answer (ref key)))).
Definition ex := strlit "ex".
Definition extend args := DecCall ex One (strlit "node_new_ext") args (close ex).
Definition collapse e args (f g:exp 64) xs ys :=
 Seq (If e (fault args) Skip) (Dec (strlit "ck") One f (Seq (If g (fault xs) Skip) (extend ys))).
Lemma stored s a i v : has top a s->eval s (cell top i)=Some v->v=Val (memory s (plus a i)).
Proof.
 intros A G. destruct (Access.load _ _ _ G) as (w&Y&_&->).
 pose proof (WordData.add _ _ _ _ _ (var _ _ _ A) (lit_ok s i)) as T. unfold gives in T.
 change (eval s (SpineWrite.field top i)=Some (V (plus a i))) in T.
 rewrite T in Y;injection Y as <-;reflexivity.
Qed.
Lemma store s key t a i j : pool s ->w2n a+i<line->has key a s->
 run (put key i (cell top j)) s None t->stable s t /\ locals t=locals s.
Proof.
 intros P M H E. apply (LowerWrite.any s key a i (cell top j) t P M H);[|exact E].
 intros v X. destruct (Access.scalar_load _ _ _ X) as (w&->);reflexivity.
Qed.
Lemma pop s t key a b d height bound : key<>top->key<>mode->pool s->base s a b height->
 has top a s->has mode (W 0) s->has key d s->fits d 32->credit s height 0<bound->
 run (close key) s None t->paid bound t.
Proof.
 intros Y Z P L A X D F R E.
 destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (u&G&J).
 destruct (LowerWrite.after _ _ _ _ _ J eq_refl Logic.I) as (h&B&K).
 destruct (LowerWrite.after _ _ _ _ _ K eq_refl Logic.I) as (g&H&M).
 destruct (store s key u d 8 _ P ltac:(unfold fits in F;lia) D G) as [U I].
 destruct (store u key h d 16 _ (proj1 U) ltac:(unfold fits in F;lia) (CellVars.read_set s u _ _ D I) B) as [V0 J0].
 pose proof (Partition.chain _ _ _ U V0) as T.
 assert (Q:locals h=locals s) by congruence.
 destruct (keep_base _ _ _ _ _ T L) as [_ [W [W1 W2]]].
 destruct (Unpack.setting _ _ _ _ _ H) as (v&N&_&->).
 pose proof (stored h a 0 v (CellVars.read_set s h _ _ A Q) N) as v0.
 rewrite Cyclic.zero,W1 in v0. subst v.
 destruct (LoopCases.set _ _ _ _ _ _ (var _ _ _ (FrameFields.other h top key (Val (Word b)) d Y
 (CellVars.read_set s h _ _ D Q))) M) as [_ ->].
 apply (result0 _ b height d bound);[exact (proj1 T)|exact (down h a b _ W W2)| | |apply WordData.local|exact F|].
 - apply FrameFields.other;[discriminate|apply WordData.local].
 - do 2 (apply FrameFields.other;[discriminate|]);exact (CellVars.read_set s h _ _ X Q).
 - change (credit h height 0<bound);rewrite (coins s h _ _ (proj1 (proj2 T)));assumption.
Qed.
Lemma extension s t a b height args bound :proper s->pool s->base s a b height->
 has top a s->has mode (W 0) s->credit s height 0<bound->
 run (extend args) s None t ->paid bound t.
Proof.
 intros C P L A X R E.
 destruct (BorrowWrite.after _ _ _ _ _ _ _ C E) as (v&u&h&(vs&_&B)&Y&H&->).
 destruct (NewNode.extension _ _ _ _ C P B) as (d&->&[D _]&T).
 set (g:=Meter.later s ex (V d) u) in *.
 restore_ok. refine (pop g h ex a b d height bound _ _ (proj1 T) (keep_base s g a b _ T L)
 (CellVars.later s u ex top _ _ ltac:(discriminate) A) (CellVars.later s u ex mode _ _ ltac:(discriminate) X)
 (WordData.local _ _ _) _ _ H);try discriminate.
 - unfold fits;lia.
 - rewrite (coins s g _ _ (proj1 (proj2 T)));assumption.
Qed.
Lemma on_extension s t a b height e args (f g:exp 64) xs ys bound :
 proper s->pool s->base s a b height->has top a s->has mode (W 0) s->credit s height 0<bound->
 run (collapse e args f g xs ys) s None t->paid bound t.
Proof.
 intros C P L A X R E.
 destruct (Unpack.scope _ _ _ _ _ _ _ (Terminal.guard s e args _ None _ C Logic.I E)) as (y&u&_&_&G&->).
 restore_ok. set (j:=set_var (strlit "ck") y s) in *.
 refine (extension j u a b height ys bound C P L _ _ R (Terminal.guard j g xs _ None _ C Logic.I G));
 apply FrameFields.other;[discriminate|exact A|discriminate|exact X].
Qed.
