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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk Slices Uncompact ResolveStep DecodeStack PackRecord PackFields Leaves DecodePath DecodeCredit DecodePush Columns DecodeResolve DecodePop DecodeClose BranchAdvance BranchValue.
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

Import BranchAdvance.


Definition hash := strlit "hash".
Definition publish e := If e (put answer 24 (ref hash)) Skip.
Definition decide p q := If (Cmp Equal (cell top 8) (lit 1)) p q.
Definition returning e p q := Dec hash One (cell top 80)
 (Seq (publish e) (decide p q)).
Definition action e p q := If (FrameCode.eq0 (ref top)) (Assign Local go (lit 0)) (returning e p q).
Definition unary p := forall s t a b height bound,
 proper s->pool s->base s a b height->has top a s->has mode (W 0) s->credit s height 0<bound->
 run p s None t->paid bound t.
Definition multi p := forall s t a b d i height w,proper s->pool s->node s a b d i height->
 has top a s->has mode (W 0) s->has answer w s->run p s None t->paid (credit0 s i height) t.
Lemma one e args (f g:exp 64) xs ys :unary (collapse e args f g xs ys).
Proof. intros s t a b height bound;exact (on_extension s t a b height e args f g xs ys bound). Qed.
Lemma many e args p :final p->multi (BranchValue.process e args p).
Proof. intros F s t a b d i height w;exact (BranchValue.acts s t a b d i height e args p w F). Qed.
Lemma hash_store s t e w b :pool s->has answer w s->fits w 32->has hash b s->
 run (publish e) s None t->stable s t /\ locals t=locals s.
Proof.
 intros P A F H E. destruct (FrameFields.fork _ _ _ _ _ _ E) as (x&_&U);destruct (negb _).
 - exact (LowerWrite.field s answer w 24 (ref hash) b t P ltac:(unfold fits in F;lia) A H U).
 - destruct (LoopCases.skip _ _ _ U) as [_ ->];split;[exact (Partition.id s P)|reflexivity].
Qed.
Lemma choose s t a height w p q :unary p->multi q->proper s->pool s->pile s a height->mapped a->
 has top a s->has mode (W 0) s->has answer w s->run (decide p q) s None t->paid (credit s height 0) t.
Proof.
 intros U V0 C P L M A X W E.
 destruct (FrameFields.compared _ _ _ _ _ _ _ _ E) as (x&y&F&G&J).
 unfold gives in G;cbn [lit eval] in G;injection G as <-.
 pose proof (stored s a 8 _ A F) as H.
 destruct (extract s a height L M) as (b&n0&k&B&T&->).
 destruct T as [Z|d i Z D R Y I];unfold tag in Z;rewrite Z in H;injection H as ->.
 - refine (U s t a b n0 _ C P B A X _ J). unfold credit;lia.
 - exact (V0 s t a b d i n0 w C P (conj B (conj Z (conj D (conj R (conj Y I))))) A X W J).
Qed.
Lemma nonempty s t a height w e p q :unary p->multi q->proper s->pool s->pile s a height->a<>W 0->
 has top a s->has mode (W 0) s->has answer w s->fits w 32->
 run (returning e p q) s None t->paid (credit s height 0) t.
Proof.
 intros U V0 C P L N A X W F E.
 assert (M:mapped a) by (destruct L as [L _];inversion L;subst;[contradiction|assumption]).
 destruct (Unpack.scope _ _ _ _ _ _ _ E) as ([[b]| | ]&u&_&Y&H&->);try discriminate Y.
 restore_ok.
 set (g:=set_var hash (Val (Word b)) s) in *.
 destruct (LowerWrite.after _ _ _ _ _ H eq_refl Logic.I) as (h&G&J).
 destruct (hash_store g h e w b P (FrameFields.other s hash answer _ _ ltac:(discriminate) W) F (WordData.local _ _ _) G) as [R B].
 rewrite <- (coins s h _ _ (proj1 (proj2 R))).
 refine (choose h u a height w p q U V0 (outcome_ok _ g _ _ C G) (proj1 R) (move s h a _ R L) M _ _ _ J);
 refine (CellVars.read_set g h _ _ _ B);apply FrameFields.other;[discriminate|exact A|discriminate|exact X|discriminate|exact W].
Qed.
Theorem zero s t a height w e p q :unary p->multi q->proper s->pool s->pile s a height->
 has top a s->has mode (W 0) s->has answer w s->fits w 32->
 run (action e p q) s None t->paid (credit s height 0) t.
Proof.
 intros U V0 C P L A X W F E. destruct (FrameFields.equal_case _ _ _ _ _ _ E) as [[_ H]|(b&B&N&H)].
 - destruct (LoopCases.set _ _ _ _ _ _ (lit_ok s 0) H) as [_ ->]. left;apply WordData.local.
 - change (has top b s) in B;unfold has in B,A;rewrite A in B;injection B as <-.
   exact (nonempty s t a height w e p q U V0 C P L N A X W F H).
Qed.
