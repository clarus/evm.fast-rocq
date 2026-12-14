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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances MeterCall Quiet Rate Sweep Tables LocalRate Ledger MeasuredPhase InsertScan Observation Bridge LayerBound Threshold WideClaim Bands Classes .
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population LiveCost LiveCall LiveRate Boundaries LivePhase Euclidean DispatchScope SmallerScan StackMap FrameCode FrameFields FrameContract FrameVisits FrameChain FrameRefund GradeTable Epilogue SmallerClaim TrimTurns PruneBound FillBound WitnessBound FrameStarted StartResult FinishAction LoopPrice PoolRelease PoolAll FrameClaims DispatchCount HeapBound HeavyRates ClassFollow AccountMap RootStart RootPrologue RootPrefix RootClose PrologueCode RootInputs SmallResult HeavyClaim NativeDispatch OpcodeTree OpcodeRange Grade TableGuard PruneSites FillCode CertificateChain SmallEntry SmallMenu EntryTarget LoopEntry.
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
Local Opaque Bands.route_for ClassFollow.result.

From Candidate.Round Require Import Four.
Local Opaque SmallResult.residual LayerBound.transactions LayerBound.largeTurns LayerBound.frames LayerBound.smallTurns.

(** Recover the four individual assumptions of the starting study. *)
Lemma weaken (p:state 64 HostMemory->N->N) n k:n<=k->StageBudget p n->StageBudget p k.
Proof. intros H X i G s P j o evs C M;exact (N.le_trans _ _ _ (X _ G _ P _ _ _ C M) H). Qed.
Theorem four:EntryTarget.start->CertificateChain.residual->
 StageBudget LayerBound.frames (2^77) /\ StageBudget LayerBound.transactions (2^77) /\
 StageBudget LayerBound.largeTurns (2^83) /\ StageBudget LayerBound.smallTurns (2^89).
Proof.
 intros M A. pose proof (LoopEntry.all _ _ M) as F.
 split;[exact (weaken _ HeavyClaim.total (2^77) ltac:(vm_compute;discriminate) (HeavyClaim.turns F))|].
 split;[exact (weaken _ HeavyClaim.tx (2^77) ltac:(vm_compute;discriminate) HeavyClaim.tx_exact)|].
 split;[exact (weaken _ HeavyClaim.heavy (2^83) ltac:(vm_compute;discriminate) (HeavyClaim.large F))|].
 exact (SmallResult.settle F A).
Qed.

Theorem starting_price:EntryTarget.start->CertificateChain.residual->
 Certificate (Finite.priced baselineSubmission LayerBound.price) (NatE.finite LayerBound.price).
Proof. intros M A. destruct (four M A) as (F&T&H&S). exact (LayerBound.claim F T H S). Qed.
