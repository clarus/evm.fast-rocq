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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice InheritCost FinishCode FinishLocals SwitchFrame InheritLogs ExpChecked PushChecked FinishGrade ReleaseMarks PaintCode PaintWord PaintLoop PaintEffect Buffer PushCode PushWorld ReturnCopy CopyStep ResumeRule ResumePaid ResumeBranch.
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


Lemma branches_ok Q m0 g R f fs s r t :ResumeBranch.rules Q m0 g R->
 chain m0 g (f::fs)->Q m0 (g::f::fs)->image s=SwitchFrame.change m0 f->
 shape m0 g s->proper s->Trap.relevant r->run branches s r t->
 stage R (budget m0 g f fs) r (image t).
Proof.
 intros M C X I [H [Y V0]] P Z E.
 pose proof (proj2 (proj2 (proj2 M))) as [D [L A]].
 destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&_&B).
 destruct (negb _).
 - destruct (Unpack.scope _ _ _ _ _ _ _ B) as (v&u&_&_&G&->).
   exact (ResumeBranch.choose _ _ _ _ _ _ (set_var empty_ptr v s) _ _ _ M C X I
    (FrameFields.other s empty_ptr child _ _ ltac:(discriminate) H)
    P (FinishGrade.created _ D) Z G).
 - assert (J:forall z u,Trap.relevant z->run (settle good_tail) s z u->stage R (budget m0 g f fs) z (image u)).
   { intros z u;exact (ResumeBranch.choose _ _ _ _ _ _ s _ _ _ M C X I H P (FinishGrade.returned _ D)). }
   destruct (Unpack.separate _ _ _ _ _ B) as [[W F]|(u&F&K)].
   + exact (J _ _ Z F).
   + assert (T:shape m0 g u).
     { apply (FinishLocals.transfer _ _ s);[exact (FinishLocals.kept (settle good_tail) _ _ eq_refl F)|].
       split;[exact H|split;assumption]. }
     destruct (CopyStep.transfer _ _ _ _ _ _ _ L (outcome_ok _ _ _ _ P F)
      (J None _ Logic.I F) (proj2 (proj2 T)) K) as [-> R0]. exact R0.
Qed.
Theorem resume_ok Q m0 g R f fs s r t :ResumeBranch.rules Q m0 g R->
 chain m0 g (f::fs)->Q m0 (g::f::fs)->image s=SwitchFrame.change m0 f->
 shape m0 g s->proper s->Trap.relevant r->run resume s r t->
 exists k,with_guard R (image t) k /\ k<total m0 (g::f::fs).
Proof.
 intros M C X I H P Z E.
 assert (D:InheritLogs.final R (budget m0 g f fs) r (image t)).
 { destruct (Unpack.separate _ _ _ _ _ E) as [[W F]|(u&F&K)].
   - pose proof (branches_ok _ _ _ _ _ _ _ _ _ M C X I H P Z F) as N.
     destruct r;[exact N|contradiction].
   - destruct (proj2 (proj2 (proj2 M))) as [A [_ B]].
     pose proof (FinishLocals.transfer _ _ _ _ (FinishLocals.kept branches _ _ eq_refl F) H) as T.
     exact (ReleaseMarks.exit_ok _ _ _ _ _ _ _ A B (outcome_ok _ _ _ _ P F)
       (branches_ok _ _ _ _ _ _ _ None _ M C X I H P Logic.I F) (proj1 (proj2 T)) K). }
 destruct (InheritLogs.served _ _ _ _ D Z) as (n&J&L).
 exists n;split;[exact J|]. unfold budget in L;cbn [total] in L |- *.
 pose proof (FrameChain.positive m0 g);lia.
Qed.
