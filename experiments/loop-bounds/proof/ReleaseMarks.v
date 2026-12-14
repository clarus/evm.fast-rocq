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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice InheritCost FinishCode FinishLocals SwitchFrame InheritLogs ExpChecked PushChecked FinishGrade.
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

Definition allowed Q m g :=
 callee (with_guard Q) release [V (read m (cont g) 48)] Open /\
 callee (with_guard Q) drop [V (read m (cont g) 56)] Open.
Lemma exit_ok Q m g s k r t :auxiliary Q->allowed Q m g->proper s->
 has_level (with_guard Q) Open k (image s)->saved_marks m g s->run exit s r t->
 InheritLogs.final Q k r (image t).
Proof.
 intros M [A B] P I [H F] E.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W0 X]|(u&X&T)].
 - pose proof (FinishGrade.single _ _ _ _ _ _ _ _ P I H A X) as U. destruct r;[exact U|contradiction].
 - pose proof (FinishGrade.single _ _ _ _ _ _ _ _ P I H A X) as U.
   pose proof (outcome_ok _ _ _ _ P X) as D.
   pose proof (FinishLocals.kept (issue release [ref mark]) _ _ eq_refl X frame_mark _ F) as G.
   destruct (Unpack.separate _ _ _ _ _ T) as [[W0 Y]|(h&Y&L)].
   + pose proof (FinishGrade.single _ _ _ _ _ _ _ _ D U G B Y) as V0. destruct r;[exact V0|contradiction].
   + pose proof (FinishGrade.single _ _ _ _ _ _ _ _ D U G B Y) as V0.
     pose proof (outcome_ok _ _ _ _ D Y) as Z.
     assert (K:ensures (with_guard Q) Open (Seq (issue bump [lit 1]) success) Open Closed).
     { eapply GradeRules.seq;[apply FinishGrade.use;apply BasicGas.counter;exact (proj1 (proj2 M))|].
       apply GradeRules.exit;reflexivity. }
     exact (K _ _ _ _ Z V0 L).
Qed.
