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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk Slices Uncompact ResolveStep DecodeStack PackRecord PackFields Leaves DecodePath DecodeCredit DecodePush Columns DecodeResolve DecodePop DecodeClose BranchAdvance.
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

Definition dest := Op Add [ref br;lit 32;Panop Mul [ref ix;lit 8]].
Definition count e args := If e (put top 40 (Op Add args)) Skip.
Definition assign e args p :=
 Seq (Store dest (ref answer)) (Seq (count e args) (action p)).
Definition process e args p :=
 Dec br One (cell top 16) (Dec ix One (cell top 32) (assign e args p)).
Lemma write s t d i w :pool s->has br d s->fits d 176->has ix (W i) s->i<16->has answer w s->
 run (Store dest (ref answer)) s None t->stable s t /\ locals t=locals s.
Proof.
 intros P H F X I A E.
 assert (Y:gives s dest (W (w2n d+(32+i*8)))).
 { apply Triple.nested. apply add_n;[exact (as_n _ _ _ (var _ _ _ H))|].
   apply add_n;[apply lit_ok|apply LastDigit.mul;exact X]. }
 refine (Slices.store s t (W (w2n d+(32+i*8))) dest (ref answer) P _ Y _ E).
 - unfold fits in F;pose proof Partition.bounded;rewrite natural;lia.
 - intros v G. change (eval s (ref answer)=Some (V w)) in A. rewrite A in G;injection G as <-;reflexivity.
Qed.
Lemma on_count s t a b d i height e args :proper s->pool s->node s a b d i height->has top a s->
 run (count e args) s None t->pool t /\ node t a b d i height /\ same s t /\ locals t=locals s.
Proof.
 intros C P L A E. destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&_&U). destruct (negb _).
 - assert (exists x,gives s (Op Add args) x) as (x&X).
   { destruct U as [G H]. unfold put in G. rewrite evaluate_unfold in G;cbn [evaluate_body] in G.
     destruct (eval s (SpineWrite.field _ _)) as [[[u]| | ]|];try discriminate G.
     destruct (eval s (Op Add args)) as [v|] eqn:Q;[|discriminate G].
     destruct (Iteration.operator _ _ _ _ Q) as (x&->);exists x;assumption. }
   destruct (node_change s t a b d i height x 40 _ L C P ltac:(lia) A X U) as (Q&F&H&K).
   split;[exact Q|split;[apply K;[exact (proj2 (proj2 (proj2 (proj2 (proj2 L)))))|reflexivity]|auto]].
 - destruct (LoopCases.skip _ _ _ U) as [_ ->];split;[exact P|split;[exact L|split;reflexivity]].
Qed.
Lemma fill s t a b d i height e args p w :final p->proper s->pool s->node s a b d i height->
 has top a s->has mode (W 0) s->has br d s->has ix (W i) s->has answer w s->
 run (assign e args p) s None t->paid (credit0 s i height) t.
Proof.
 intros F C P L A X D Y W E.
 destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (u&B&J).
 destruct (LowerWrite.after _ _ _ _ _ J eq_refl Logic.I) as (h&G&K).
 pose proof L as [_ [_ [_ [Q [_ I]]]]].
 destruct (write s u _ _ _ P D Q Y I W B) as [R Z].
 pose proof (outcome_ok _ _ _ _ C B) as C1.
 destruct (on_count u h _ _ _ _ _ _ _ C1 (proj1 R) (keep_node _ _ _ _ _ _ _ R L)
  (CellVars.read_set s u _ _ A Z) G) as (P0&N&U&T).
 assert (O:locals h=locals s) by congruence.
 assert (M:same s h) by (unfold same;rewrite U;exact (proj1 (proj2 R))).
 unfold credit0. rewrite <- (coins s h _ _ M).
 exact (advance h t _ _ _ _ _ _ F (outcome_ok _ _ _ _ C1 G) P0 N
   (CellVars.read_set s h _ _ A O) (CellVars.read_set s h _ _ X O)
   (CellVars.read_set s h _ _ D O) (CellVars.read_set s h _ _ Y O) K).
Qed.
Theorem acts s t a b d i height e args p w :final p->proper s->pool s->node s a b d i height->
 has top a s->has mode (W 0) s->has answer w s->run (process e args p) s None t->paid (credit0 s i height) t.
Proof.
 intros F C P L A X W E.
 destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&V0&_&G&->).
 destruct (Unpack.scope _ _ _ _ _ _ _ G) as (z&h&Z&_&J&->).
 pose proof L as [_ [_ [D [_ [Y _]]]]].
 pose proof (stored s a 16 _ A V0) as H;rewrite D in H;subst v.
 pose proof (stored (set_var br (Val (Word d)) s) a 32 _ (FrameFields.other s br top (Val (Word d)) a ltac:(discriminate) A) Z) as R.
 change (z=Val (memory s (plus a 32))) in R;rewrite Y in R;subst z.
 do 2 restore_ok.
 set (g:=set_var ix (Val (Word (WordData.W i))) (set_var br (Val (Word d)) s)) in *.
 refine (fill g h a b d i height e args p w F C P L _ _ _ (WordData.local _ _ _) _ J);
 repeat (apply FrameFields.other;[discriminate|]);try assumption;apply WordData.local.
Qed.
