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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population LiveCost LiveCall LiveRate Boundaries LivePhase Euclidean DispatchScope SmallerScan StackMap FrameCode FrameFields FrameContract FrameVisits FrameChain FrameRefund GradeTable Epilogue SmallerClaim TrimTurns PruneBound FillBound WitnessBound FrameStarted StartResult FinishAction LoopPrice PoolRelease PoolAll FrameClaims DispatchCount HeapBound HeavyRates ClassFollow AccountMap RootStart RootPrologue RootPrefix RootClose PrologueCode RootInputs SmallResult HeavyClaim NativeDispatch OpcodeTree OpcodeRange Grade TableGuard PruneSites FillCode CertificateChain SmallEntry SmallMenu MixedLedger ResidualLimit LoopEntry.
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

(** A pointwise form that needs the residual of just the execution
    at hand, rather than a uniform bound on it. *)
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
Definition start:=LoopEntry.initial Allowances.frames HeavyClaim.fuel.
Theorem pointwise:start->forall i o evs,
 declaredGasLimit i<=200000000->sourceBehaviour i=Terminate o evs->coveredOutcome o->
 forall s k,Tight.ready i s->Minimal s entryName k o evs->
 Within (NatE.finite (MixedLedger.cost (MixedLedger.due s k))) (matchingExecutionAt baselineSubmission i o evs).
Proof.
 intros M i o evs G T C s k R E.
 destruct (SlimResult.pointwise _ _ _ G T C _ _ R E) as (n&L&Y).
 exists n. split;[|exact Y]. cbn [Allows] in *. unfold MixedLedger.cost.
 rewrite SlimResult.linear in *. pose proof (MixedLedger.source (LoopEntry.all _ _ M) _ G _ R _ _ _ C E). lia.
Qed.
Theorem first_only:start->CertificateChain.residual->
 Certificate (Finite.priced baselineSubmission HeavyClaim.price) (NatE.finite HeavyClaim.price).
Proof. intros M;apply CertificateChain.target,LoopEntry.all,M. Qed.
Theorem admissible:
 (exists n,StageBudget SmallResult.residual n /\ ResidualLimit.price n<referenceK) <->
 StageBudget SmallResult.residual ResidualLimit.budget.
Proof.
 split.
 - intros (n&A&B) i G s P k o evs C H.
   apply (proj1 (ResidualLimit.sharp _)) in B.
   exact (N.le_trans _ _ _ (A _ G _ P _ _ _ C H) B).
 - intros A. exists ResidualLimit.budget. split;[exact A|apply ResidualLimit.sharp;reflexivity].
Qed.
Theorem sufficient:start->StageBudget SmallResult.residual ResidualLimit.budget->
 Certificate (Finite.priced baselineSubmission (ResidualLimit.price ResidualLimit.budget))
 (NatE.finite (ResidualLimit.price ResidualLimit.budget)).
Proof. intros M;apply ResidualLimit.record,LoopEntry.all,M. Qed.
