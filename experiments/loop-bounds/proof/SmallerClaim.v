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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances MeterCall Quiet Rate Sweep Tables LocalRate Ledger MeasuredPhase InsertScan Observation Bridge LayerBound Threshold WideClaim.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population LiveCost LiveCall LiveRate Boundaries LivePhase Euclidean DispatchScope SmallerScan StackMap FrameCode FrameFields FrameContract FrameVisits FrameChain FrameRefund GradeTable Epilogue.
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
Implicit Types (m:Table) (k n c:N).
Import LiveCost.
From Candidate Require Import ParseBreak RollOption FeeTable.
Import LiveCost.
Import LivePhase.
From InitE.InitE Require Import SubmissionModel NatE Challenge.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Finite SmartBudget EndToEnd SlimResult.
Local Opaque baselineSubmission phaseA phaseB.

Definition price := Eval vm_compute in (price4 (Bridge.paid+SmallerScan.debit)).
Definition target := Eval vm_compute in (LayerBound.estimate DispatchScope.budget (slots 16) (2^83) (2^89)).
Lemma improved : price<WideClaim.price /\ price<10^295 /\
 target<LayerBound.price /\ target<referenceK.
Proof. repeat split;vm_compute;reflexivity. Qed.
Definition frames := times Allowances.frames (2^46).
Theorem frame_step Q :
 StackMap.ready_guard Q->GradeTable.correct (FrameChain.with_guard Q) StackMap.pending ->
 FrameContract.action (FrameChain.with_guard Q) FrameCode.finish FrameFields.subframe ->frames.
Proof.
 intros (I&X&R&A) H F. refine (FrameVisits.turns _ _ I).
 constructor;[exact (StackMap.action_ok _ A H)|exact F|exact (FrameRefund.recover_guard _ X)|exact (Epilogue.settle _ R)].
Qed.
Theorem claim :
 times Allowances.truncate (2^448) ->
 times Allowances.pop (2^640) ->
 times Allowances.encode (2^640) ->
 times Allowances.witness (2^448) ->
 frames ->
 Certificate (Finite.priced baselineSubmission price) (NatE.finite price).
Proof.
 intros A B C D E.
 assert (K:price4 (Bridge.paid+SmallerScan.debit)=price) by (vm_cast_no_check (eq_refl price)).
 rewrite <-K. apply Bridge.from_validation. exact (SmallerScan.validation A B C D E).
Qed.
Theorem lean : frames->StageBudget LayerBound.largeTurns (2^83)->StageBudget LayerBound.smallTurns (2^89)->
 Certificate (Finite.priced baselineSubmission target) (NatE.finite target).
Proof.
 intros F H S.
 assert (K:LayerBound.estimate DispatchScope.budget (slots 16) (2^83) (2^89)=target)
 by (vm_cast_no_check (eq_refl target)).
 rewrite <-K. exact (LayerBound.sufficient _ _ _ _ (DispatchScope.allowance F) DispatchScope.transactions H S).
Qed.
Set Printing Width 10000.
Eval vm_compute in price.
Eval vm_compute in target.
