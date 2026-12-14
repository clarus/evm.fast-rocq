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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population LiveCost LiveCall LiveRate Boundaries LivePhase Euclidean DispatchScope SmallerScan StackMap FrameCode FrameFields FrameContract FrameVisits FrameChain FrameRefund GradeTable Epilogue SmallerClaim TrimTurns PruneBound FillBound WitnessBound FrameStarted StartResult FinishAction LoopPrice PoolRelease PoolAll FrameClaims DispatchCount HeapBound HeavyRates ClassFollow AccountMap RootStart RootPrologue RootPrefix RootClose PrologueCode RootInputs SmallResult HeavyClaim NativeDispatch OpcodeTree OpcodeRange Grade TableGuard PruneSites FillCode CertificateChain SmallEntry SmallMenu MixedLedger.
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

(** Largest allowance in this cost model with the established uniform
    bounds for F, T and H. This does not claim optimality of the model. *)
Definition prior :=Eval vm_compute in (Four.mix HeavyClaim.total HeavyClaim.tx HeavyClaim.heavy 0).
Definition budget:=Eval vm_compute in ((MixedLedger.limit-prior)/654).
Definition price n:=MixedLedger.cost (prior+654*n).
Lemma prior_exact:Four.mix HeavyClaim.total HeavyClaim.tx HeavyClaim.heavy 0=prior.
Proof. vm_compute;reflexivity. Qed.
Theorem sharp n:price n<referenceK <-> n<=budget.
Proof.
 unfold price;rewrite MixedLedger.threshold.
 assert (A:prior+654*budget<=MixedLedger.limit) by (vm_compute;discriminate).
 assert (B:MixedLedger.limit<prior+654*(budget+1)) by (vm_compute;reflexivity).
 lia.
Qed.
Theorem narrow:price SmallResult.budget=HeavyClaim.price.
Proof. vm_compute;reflexivity. Qed.
Theorem record n:times Allowances.frames HeavyClaim.fuel->StageBudget SmallResult.residual n->
 Certificate (Finite.priced baselineSubmission (price n)) (NatE.finite (price n)).
Proof.
 intros M A. apply MixedLedger.pay;[exact M|]. intros i G s P k o e C H.
 pose proof (HeavyClaim.turns M _ G _ P _ _ _ C H).
 pose proof (HeavyClaim.tx_exact _ G _ P _ _ _ C H).
 pose proof (HeavyClaim.large M _ G _ P _ _ _ C H).
 specialize (A _ G _ P _ _ _ C H).
 rewrite <-prior_exact. unfold MixedLedger.due,Four.mix. lia.
Qed.
Theorem conditional Q n:CertificateChain.rules Q->RootInputs.rules Q HeavyClaim.fuel->
 RootInputs.limit CertificateChain.maximum->StageBudget SmallResult.residual n->
 Certificate (Finite.priced baselineSubmission (price n)) (NatE.finite (price n)).
Proof.
 intros H S A. apply record. refine (CertificateChain.frames _ _ _ H S _).
 - unfold HeavyClaim.fuel;lia.
 - refine (RootInputs.enough _ _ _ (proj1 S) A). unfold CertificateChain.maximum,HeavyClaim.fuel;lia.
Qed.
Set Printing Width 10000.
Eval vm_compute in (prior,budget,price budget,price (budget+1)).
