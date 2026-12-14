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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice HeaderReturn HeapRoom HeapAddress LastDigit.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally.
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

Definition local_store key src := Store (ref key) src : prog 64.
Lemma first key s a e w t : proper s->has key a s ->gives s e w ->run (local_store key e) s None t->
 mapped a /\ locals t=locals s /\ globals t=globals s /\ memory t=(a =+ Word w) (memory s).
Proof.
 intros C A B [E R]. unfold local_store in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 change (eval s (ref key)=Some (ValWord a)) in A. unfold gives,V in B. rewrite A,B in E.
 cbn [ValWord flatten mem_stores] in E;unfold mem_store in E.
 destruct (classical_dec _) as [X|];[|reject E]. injection E as <-.
 split;[exact (word_mapped _ _ C X)|repeat split;reflexivity].
Qed.
Definition outside s t a k := globals t=globals s /\ locals t=locals s /\
 forall w,w2n w<w2n a \/ w2n a+k<=w2n w->memory t w=memory s w.
Lemma field_saved key i s a e w t k : i<k->w2n a+k<2^64 ->has key a s ->gives s e w->
 run (put key i e) s None t->outside s t a k.
Proof.
 intros I X A B [E R]. unfold put in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 pose proof (WordData.add _ _ _ _ _ (WordData.var _ _ _ A) (lit_ok s i)) as Y.
 fold (field key i) in Y. unfold gives,V in Y,B. rewrite Y,B in E.
 cbn [ValWord flatten mem_stores] in E;unfold mem_store in E.
 destruct (classical_dec _) as [Z|];[|reject E]. injection E as <-.
 split;[reflexivity|split;[reflexivity|]].
 intros c K. cbn [set_memory memory]. unfold UPDATE. destruct (decide _) as [J|];[|reflexivity].
 subst c. fold (plus a i) in K. rewrite Cyclic.small_add in K by lia. lia.
Qed.
Lemma after key sh f args p s t : proper s->run (DecCall key sh f args p) s None t ->
 exists v u h,actual s f args (Some (panSem.Return v)) u /\ shape_of v=sh /\
 run p (Meter.later s key v u) None h /\ t=restore key s h.
Proof.
 intros C E. destruct (binding_run _ _ _ _ _ _ _ _ C E) as
 (u&z&A&[(v&h&->&Y&B&->)|(K&<-&_)]);[exists v,u,h;auto|contradiction].
Qed.
Lemma narrower s u t k (g:word 64) b : pitch k ->cursor s g->b=Scratch.fresh g k->cursor u b->
 Borrow.kept (image s) (image u)->memory u=memory s->mapped b->outside u t b k->
 Borrow.lower (image s) (image t).
Proof.
 intros P C H U K V M [G [_ T]]. subst b. pose proof (SpineAlloc.below _ _ P M) as B.
 split;[intros f X;cbn [image FrameFields.reg] in *;rewrite G;exact (K _ X)|]. split.
 - intros w A y J. change (cursor s w) in A. unfold cursor in C,A. rewrite C in A;injection A as <-.
   cbn [image mem]. rewrite <- V. apply T;right;lia.
 - intros w A. change (cursor s w) in A. unfold cursor in C,A. rewrite C in A;injection A as <-.
   exists (Scratch.fresh g k). split;[unfold ptr;cbn [image FrameFields.reg];rewrite G;exact U|lia].
Qed.
