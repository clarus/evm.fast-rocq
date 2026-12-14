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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population LiveCost LiveCall LiveRate Boundaries LivePhase Euclidean DispatchScope SmallerScan StackMap FrameCode FrameFields FrameContract FrameVisits FrameChain FrameRefund GradeTable Epilogue SmallerClaim TrimTurns PruneBound FillBound WitnessBound FrameStarted StartResult FinishAction LoopPrice PoolRelease PoolAll.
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


Implicit Types (Q:FrameFields.World->list FrameChain.Pair->Prop).

Definition rules Q :=FrameRefund.stable Q /\ Epilogue.rule Q /\ StackMap.stack_guard Q /\
 GradeTable.correct (FrameChain.with_guard Q) StackMap.pending /\ FinishAction.rules Q.
Lemma laws Q :rules Q->FrameContract.laws (FrameChain.with_guard Q).
Proof.
 intros (X&R&A&H&F). constructor.
 - exact (StackMap.action_ok _ A H).
 - exact (FinishAction.checked _ F).
 - exact (FrameRefund.recover_guard _ X).
 - exact (Epilogue.settle _ R).
Qed.
Theorem lean Q :rules Q->StartResult.rules Q (2^46)->
 StageBudget LayerBound.largeTurns (2^83)->StageBudget LayerBound.smallTurns (2^89)->
 Certificate (Finite.priced baselineSubmission SmallerClaim.target) (NatE.finite SmallerClaim.target).
Proof.
 intros H S. apply SmallerClaim.lean. exact (FrameStarted.bound _ (2^46) ltac:(lia) (laws _ H) S).
Qed.
Theorem wide Q :rules Q->StartResult.rules Q LoopPrice.cap->
 TableGuard.separate->PruneSites.disjoint->FillCode.disjoint->PoolRelease.restored->
 Certificate (Finite.priced baselineSubmission LoopPrice.price) (NatE.finite LoopPrice.price).
Proof.
 intros H S A B C D. refine (LoopPrice.claim A B C (PoolAll.witness D) _).
 exact (FrameStarted.bound _ LoopPrice.cap ltac:(unfold LoopPrice.cap;lia) (laws _ H) S).
Qed.
