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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population LiveCost LiveCall LiveRate Boundaries LivePhase Euclidean DispatchScope SmallerScan StackMap FrameCode FrameFields FrameContract FrameVisits FrameChain FrameRefund GradeTable Epilogue SmallerClaim TrimTurns PruneBound FillBound WitnessBound FrameStarted StartResult FinishAction LoopPrice PoolRelease PoolAll FrameClaims DispatchCount HeapBound HeavyRates ClassFollow AccountMap RootStart RootPrologue RootPrefix RootClose PrologueCode RootInputs SmallResult HeavyClaim NativeDispatch OpcodeTree OpcodeRange Grade TableGuard PruneSites FillCode CertificateChain SmallEntry SmallMenu .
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

(** A joint budget permits the actual large-loop cost of a block to
    offset its residual small-loop cost. The separate sufficient bounds
    are recovered as a corollary. *)
Definition due s k:=Four.mix (LayerBound.frames s k) (LayerBound.transactions s k)
 (LayerBound.largeTurns s k) (SmallResult.residual s k).
Definition base:=LayerBound.fixed+654*SmallResult.fixed.
Definition cost (b:N):=SlimResult.price4 (base+b).
Definition limit:=SlimResult.cutoff4-base.
Definition amount:=Four.mix HeavyClaim.total HeavyClaim.tx HeavyClaim.heavy SmallResult.budget.
Theorem source:times Allowances.frames HeavyClaim.fuel->
 forall i,declaredGasLimit i<=200000000->forall s,Tight.ready i s->
 forall k o evs,coveredOutcome o->Minimal s entryName k o evs->k<=base+due s k.
Proof.
 intros M i G s P k o e C H.
 pose proof (LayerBound.source _ _ _ _ _ G C P H) as A.
 pose proof (SmallEntry.reduce SmallResult.sites SmallResult.threshold
   (SmallMenu.extended_ok M) _ G _ P _ _ _ C H) as B.
 rewrite SmallResult.amount in B.
 change (LayerBound.smallTurns s k<=SmallResult.fixed+SmallResult.residual s k) in B.
 unfold base,due,LayerBound.bill,Four.mix in *. lia.
Qed.
Theorem pay (b:N):times Allowances.frames HeavyClaim.fuel->StageBudget due b->
 Certificate (Finite.priced baselineSubmission (cost b)) (NatE.finite (cost b)).
Proof.
 intros M A. apply SlimResult.complete. intros i G s P k o e C H.
 eapply N.le_trans;[exact (source M _ G _ P _ _ _ C H)|].
 apply N.add_le_mono_l. exact (A _ G _ P _ _ _ C H).
Qed.
Theorem separate:times Allowances.frames HeavyClaim.fuel->CertificateChain.residual->StageBudget due amount.
Proof.
 intros M A i G s P k o e C H.
 pose proof (HeavyClaim.turns M _ G _ P _ _ _ C H).
 pose proof (HeavyClaim.tx_exact _ G _ P _ _ _ C H).
 pose proof (HeavyClaim.large M _ G _ P _ _ _ C H).
 specialize (A _ G _ P _ _ _ C H). unfold due,amount,Four.mix. lia.
Qed.
Theorem threshold (b:N):cost b<referenceK <-> b<=limit.
Proof.
 unfold cost,limit;rewrite SlimResult.crosses.
 assert (base<=SlimResult.cutoff4) by (vm_compute;discriminate). lia.
Qed.
Theorem agrees:cost amount=HeavyClaim.price.
Proof. vm_compute;reflexivity. Qed.
Set Printing Width 10000.
Eval vm_compute in (base,amount,limit,limit-amount).
