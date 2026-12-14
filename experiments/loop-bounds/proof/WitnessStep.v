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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk Slices Uncompact ResolveStep DecodeStack PackRecord PackFields Leaves DecodePath DecodeCredit DecodePush Columns DecodeResolve DecodePop DecodeClose BranchAdvance BranchValue DecodeReturn.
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



Definition owner := routine guestFn__decode_witness_node_body.
Definition step := match Allowances.witness with While _ p=>p|_=>Skip end.
Definition guard := Octets.nz go.
Definition loop := While guard step.
Lemma certified :Allowances.witness=loop.
Proof. reflexivity. Qed.
Definition test k := Cmp Equal (ref mode) (lit k).
Definition dispatch p q (r0:prog 64) := If (test 1) p (If (test 2) q r0).
Definition capable p := forall s a height k t,proper s->state_ok s a height k ->
 run p s None t->paid (credit s height k) t.
Lemma switch k i p q s t :i<3->k<3->has mode (W k) s->run (If (test i) p q) s None t->
 if k=?i then run p s None t else run q s None t.
Proof.
 intros A B H. exact (Unpack.choice _ _ _ _ _ _ _ (WordData.eq_n s _ _ _ _ (var _ _ _ H) (lit_ok s i) ltac:(lia) ltac:(lia))).
Qed.
Lemma action args e (f:exp 64) xs (g:exp 64) p q :DecodeReturn.unary p->DecodeReturn.multi q->
 capable (dispatch (DecodePush.push args e) (DecodeResolve.call f xs) (DecodeReturn.action g p q)).
Proof.
 intros U V0 s a height k t C [P [L [A [X H]]]] E.
 destruct H as [[-> [w [W F]]]|[->|[-> M]]].
 - pose proof (switch 0 1 _ _ _ _ ltac:(lia) ltac:(lia) X E) as B.
   exact (DecodeReturn.zero s t a height w g p q U V0 C P L A X W F
     (switch 0 2 _ _ _ _ ltac:(lia) ltac:(lia) X B)).
 - exact (DecodePush.one s t a height _ _ C P L A (switch 1 1 _ _ _ _ ltac:(lia) ltac:(lia) X E)).
 - pose proof (switch 2 1 _ _ _ _ ltac:(lia) ltac:(lia) X E) as B.
   exact (DecodeResolve.two s t a height _ _ C P L A M
     (switch 2 2 _ _ _ _ ltac:(lia) ltac:(lia) X B)).
Qed.
Ltac expand := cbn [step Allowances.witness at_fn Allowances.loops routine guestFn__decode_witness_node_body panLang.body List.nth List.app].
Theorem body : capable step.
Proof.
 expand. apply action;[apply DecodeReturn.one|apply DecodeReturn.many;apply BranchAdvance.end_ok].
Qed.
Lemma normal :Falls.plain step.
Proof. expand. SpineLoop.plain. Qed.
Lemma stopped s fuel : has go (W 0) s->tally fuel guard step Population.single s=0.
Proof.
 intro H;destruct fuel;[reflexivity|]. cbn [tally].
 assert (T: Contract.test s guard false) by exact (WordData.cmpnz s _ _ (var _ _ _ H) ltac:(lia)).
 unfold Contract.test in T;rewrite T;reflexivity.
Qed.
Theorem meter s a height k fuel :proper s->state_ok s a height k->
 tally fuel guard step Population.single s<=credit s height k.
Proof.
 revert s a height k. induction fuel as [|j IH];intros s a height k C H;[apply N.le_0_l|].
 cbn [tally]. destruct (eval s guard) as [[[w]| | ]|] eqn:W;try apply N.le_0_l.
 destruct (negb _) eqn:T;[|apply N.le_0_l]. destruct (clock s=?0) eqn:G;[apply N.le_0_l|].
 assert (D:enabled guard s) by (exists w;auto).
 destruct (evaluate (step,dec_clock s)) as [z u] eqn:E.
 unfold Population.single at 1. destruct (onward z) eqn:O;[|unfold credit;lia].
 pose proof (normal _ _ _ E ltac:(destruct z as [[]|];try discriminate O;exact Logic.I)) as A. subst z.
 assert (Q:state_ok (dec_clock s) a height k) by exact H.
 destruct (body (dec_clock s) a height k u C Q (conj E Completion.normal)) as [K|(b&h&x&R&K)].
 - rewrite (stopped _ _ K);unfold credit;lia.
 - change (credit u h x<credit s height k) in K.
   specialize (IH u b h x (proper_end _ _ _ _ E C) R);lia.
Qed.
