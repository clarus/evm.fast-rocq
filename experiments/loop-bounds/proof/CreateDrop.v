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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Triple Carried.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice InheritCost FinishCode FinishLocals SwitchFrame InheritLogs ExpChecked PushChecked FinishGrade ReleaseMarks PaintCode PaintWord PaintLoop PaintEffect Buffer PushCode PushWorld ReturnCopy CopyStep ResumeRule ResumePaid ResumeBranch FinishResume NoEvmErr.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
From Galette.HOL.src.combin Require Import combin.
Import WordData.
Import FrameStore.
Import FrameRefill.
Import FrameException.
Import FrameChain.
Implicit Types (f g:Pair) (fs gs:list Pair).
Import FrameCongruence.
Import FrameCode FrameStore FrameFields FrameRefill FrameChain FrameCall Grade GradeTable.
Implicit Types (l:Level) (k n:N).
Implicit Types (Q:World->list Pair->Prop) (i j:N) (e:exp 64) (key:varname).
Import Saturating.
Import Reservoir.
Import Spill.
Import StateGas CoreWrites.
Import InheritCode.
Import RefundChoice.
Import InheritCost.
Import FinishCode.
Import FinishLocals.


Import FinishGrade.



Import ResumeRule.
Implicit Types (R:World->list Pair->Prop).
Import ResumePaid.

From Candidate Require Import FeeTable.


Lemma regular name args s r t :In name NoEvmErr.roots->proper s->Trap.relevant r->
 run (issue name args) s r t->r=None.
Proof.
 intros M P Z E. destruct (Unpack.direct (Some None) _ _ _ _ _ P E) as (u&z&(vs&F&D)&T).
 destruct T as [(v&_&[A _])|(B&->&_ )];[exact A|].
 destruct (NoEvmErr.returns_only _ _ _ _ _ (NoEvmErr.closed _ M) P Z D) as [v ->]. contradiction.
Qed.
Lemma after name args p s r t :In name NoEvmErr.roots->proper s->Trap.relevant r->
 run (Seq (issue name args) p) s r t->
 exists vs u,OPT_MMAP (eval s) args=Some vs /\ returns s name vs u /\
 run p (set_locals (locals s) u) r t.
Proof.
 intros M P Z E. destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&F)].
 - contradiction (W (regular _ _ _ _ _ M P Z Y)).
 - destruct (FrameCall.regular _ _ _ _ P Y) as (vs&v&G&D&->).
   exists vs,v;auto.
Qed.
Lemma scalar s v t :returns s halt [v] t->exists w,v=V w.
Proof.
 intros (z&p&loc&ret&A&F&_). unfold lookup_code in A;rewrite code_halt in A.
 cbn [Witness.binding guestFn_frame_halt] in A.
 destruct (_ && _)%bool eqn:B in A;[|discriminate A].
 apply Bool.andb_true_iff in B as [_ M];apply bool_decide_spec in M. cbn [params] in M.
 destruct v as [[w]| |];inversion M;subst;try discriminate. exists w;reflexivity.
Qed.
Definition stopped m a m1 :=exists w x y b,m1=erased (FrameRefill.move m a w) a x y b.
Definition lose :=Seq (issue refill []) FrameException.fail_branch.
Lemma clear s a b r t :proper s->ptr (image s) ev a->ptr (image s) empty b->Trap.relevant r->
 run FrameException.fail_branch s r t ->r=None /\ exists x y,image t=erased (image s) a x y b.
Proof.
 intros P A B Z E.
 destruct (after halt _ _ _ _ _ ltac:(unfold NoEvmErr.roots;right;left;reflexivity) P Z E)
  as (vs&u&G&D&F).
 cbn [OPT_MMAP] in G. destruct (eval s (ref err)) as [v|];[|discriminate G];injection G as <-.
 destruct (scalar _ _ _ D) as [w ->].
 destruct (FrameRefill.halted _ _ _ _ A D) as (x&Y).
 assert (K:ptr (image u) ev a) by (rewrite Y;exact A).
 assert (L:ptr (image u) empty b) by (rewrite Y;exact B).
 set (g0:=set_locals (locals s) u) in *.
 destruct (FrameStore.saved g0 ev 120 (Var Global empty) a b _ _ _ K L F) as (h&H&_&T).
 assert (J:ptr (image h) ev a) by (rewrite H;exact K).
 destruct (FrameStore.stored _ _ _ _ _ _ _ _ J (lit_ok h 0) T) as [-> [U _]].
 split;[reflexivity|]. exists x,w.
 change (image h=write (image u) a 120 b) in H. rewrite U,H,Y. reflexivity.
Qed.
Lemma drop s a b r t :proper s->ptr (image s) ev a->ptr (image s) empty b->Trap.relevant r->
 run lose s r t ->r=None /\ stopped (image s) a (image t).
Proof.
 intros P A B Z E.
 destruct (after refill _ _ _ _ _ ltac:(unfold NoEvmErr.roots;left;reflexivity) P Z E) as (vs&u&G&D&F).
 injection G as <-. destruct (FrameRefill.refilled _ _ _ A D) as (w&Y).
 assert (K:ptr (image u) ev a) by (rewrite Y;exact A).
 assert (L:ptr (image u) empty b) by (rewrite Y;exact B).
 destruct (clear (set_locals (locals s) u) _ _ _ _ (FrameCall.after _ _ _ _ P D) K L Z F)
 as [-> (x&y&H)]. split;[reflexivity|]. exists w,x,y,b.
 change (image t=erased (image u) a x y b) in H. rewrite H,Y;reflexivity.
Qed.
