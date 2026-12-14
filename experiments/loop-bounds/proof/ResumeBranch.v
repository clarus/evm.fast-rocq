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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice InheritCost FinishCode FinishLocals SwitchFrame InheritLogs ExpChecked PushChecked FinishGrade ReleaseMarks PaintCode PaintWord PaintLoop PaintEffect Buffer PushCode PushWorld ReturnCopy CopyStep ResumeRule ResumePaid.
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

Definition rules Q m0 g R := rollback Q /\ accept Q m0 g R /\ InheritLogs.rule R /\
 auxiliary R /\ ReturnCopy.protected R m0 g /\ ReleaseMarks.allowed R m0 g.
Lemma extend R k s p q r t :
 (forall z u,Trap.relevant z->run p s z u->stage R k z (image u))->
 open_call (with_guard R) q->proper s->Trap.relevant r->run (Seq p q) s r t->
 stage R k r (image t).
Proof.
 intros M A P H E.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&F)].
 - exact (M _ _ H Y).
 - exact (A _ _ _ _ (outcome_ok _ _ _ _ P Y) (M None _ Logic.I Y) F).
Qed.
Lemma choose Q m0 g R f fs s p r t :rules Q m0 g R->chain m0 g (f::fs)->Q m0 (g::f::fs)->
 image s=SwitchFrame.change m0 f->has child (exec g) s->proper s->
 open_call (with_guard R) p->Trap.relevant r->run (settle p) s r t->
 stage R (budget m0 g f fs) r (image t).
Proof.
 intros [M [A [L [D U]]]] C X I H P T Z E.
 destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&_&B).
 destruct (negb _).
 - destruct (undo_first _ _ _ _ _ _ _ _ _ M P C X I H Z B) as (u&P1&Y&K&G).
   refine (extend _ _ _ _ _ _ _ _ (FinishGrade.failure _ D) P1 Z G).
   intros v h _ F. exact (ResumePaid.failed _ _ _ _ _ _ _ _ _ M A P1 Y K F).
 - assert (J:picked Q m0 f g fs (image s)).
   { split;[exact C|split;[exact X|rewrite I;constructor]]. }
   refine (extend _ _ _ _ _ _ _ _ T P Z B).
   intros v h _ F. exact (ResumePaid.good _ _ _ _ _ _ _ _ _ M A L P J H F).
Qed.
