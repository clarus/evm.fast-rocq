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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances Cyclic SavedLists RecordIO HeaderReturn HeapRoom HeapFlow HeapTest Protected Carried BlockCode Subfields.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence OpenCode OpenFields FrameOpen NoContinue Classify FrameStep FrameException FrameRefund Rollback RootDone JournalUndo RootClose StartCode BorrowWrite CreateCatch RootPrefix StartPath.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
Implicit Types (e:exp 64) (xs:list instance) (fuel:nat).
Import Lexical.
Import LexicalScan.
Import FrameCode FrameFields FrameChain FrameStore FrameCall Completion.
Implicit Types (m:World) (f g:Pair) (fs:list Pair) (Q:World->list Pair->Prop) (K:World->Prop).
Implicit Types (n k i j:N) (x y:word 64).



From Candidate Require Import InputGuard.
Import FrameCode FrameStore FrameFields WordData.
Implicit Types (key:varname) (vs:list (v 64)) (id:funname).
Import ArenaOrder.


Import NewPointer.


Import OpenCode.

Import FrameCode FrameFields Completion FrameCall FrameCode.


Import StartCode.



Definition result Q n m v :=
 (v=V (W 0)->RootVisits.initial Q n m) /\
 (forall w,v=V w->w<>W 0->exists f,FrameChain.chain m f [] /\ RootClose.zero m).
Definition successful Q n :=forall s f v t,proper s->RootPrefix.saved (image s) f->
 from s prologue [] (Some (panSem.Return v)) t->result Q n (image t) v.
Definition recovery :=forall s f v t,proper s->RootPrefix.saved (image s) f->
 fails s prologue [] v t->FrameChain.chain (image t) f [] /\
 forall m,FrameException.mark (image t) (exec f) (cont f) m->RootDone.remains m.
Definition rules Q n := RootPrefix.preserved /\ successful Q n /\ recovery.
Lemma returned Q n s v t :result Q n (image s) v->
 eval s (ref done)=Some v->run signal s None t->RootDone.guard Q n (image t).
Proof.
 intros [M A] B E.
 destruct (FrameFields.nonzero_case _ _ _ _ _ _ E) as [[Z H]|(w&X&D&H)].
 - change (eval s (ref done)=Some (V (W 0))) in Z;rewrite B in Z;injection Z as Z. destruct (LoopCases.skip _ _ _ H) as [_ ->].
   left;exact (M Z).
 - change (eval s (ref done)=Some (V w)) in X;rewrite B in X;injection X as X.
   destruct (A _ X D) as (f&C&U).
   destruct (FrameStore.stored s cc 32 _ _ _ _ _ (proj2 (proj1 C)) (lit_ok s 1) H) as [_ [-> _]].
   right;apply RootClose.complete;assumption.
Qed.
Lemma after Q n s t v (r:panSem.v 64) :result Q n (image s) v->eval s (ref done)=Some v->
 run ready s (Some (panSem.Return r)) t->RootDone.guard Q n (image t).
Proof.
 intros M A E. destruct (NoReturn.last signal _ _ _ _ eq_refl E) as (u&B&C).
 destruct (LoopCases.ret _ _ _ _ _ (lit_ok u 0) C) as [_ ->].
 exact (returned _ _ _ _ _ M A B).
Qed.
Lemma caught Q n s t v :RootDone.closed (image s)->has done (W 0) s->
 run ready s (Some (panSem.Return v)) t->RootDone.guard Q n (image t).
Proof.
 intros M A E. destruct (NoReturn.last signal _ _ _ _ eq_refl E) as (u&B&C).
 destruct (LoopCases.ret _ _ _ _ _ (lit_ok u 0) C) as [_ ->].
 pose proof (FrameFields.zero_test _ _ _ _ _ _ A B) as H.
 destruct (LoopCases.skip _ _ _ H) as [_ ->]. right;exact M.
Qed.
Lemma marked m f m1 :FrameChain.chain m f []->FrameException.mark m (exec f) (cont f) m1->
 RootDone.marked m1.
Proof.
 intros C X. exists (cont f);split.
 - unfold ptr. rewrite (FrameException.mark_regs _ _ _ _ X). exact (proj2 (proj1 C)).
 - destruct X as (w&m0&_&->). apply FrameStore.same.
Qed.
