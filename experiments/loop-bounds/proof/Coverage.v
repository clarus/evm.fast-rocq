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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population LiveCost LiveCall LiveRate Boundaries LivePhase Euclidean DispatchScope SmallerScan StackMap FrameCode FrameFields FrameContract FrameVisits FrameChain FrameRefund GradeTable Epilogue SmallerClaim TrimTurns PruneBound FillBound WitnessBound FrameStarted StartResult FinishAction LoopPrice PoolRelease PoolAll FrameClaims DispatchCount HeapBound HeavyRates ClassFollow AccountMap RootStart RootPrologue RootPrefix RootClose PrologueCode RootInputs SmallResult HeavyClaim NativeDispatch OpcodeTree OpcodeRange Grade TableGuard PruneSites FillCode CertificateChain SmallEntry SmallMenu Unconditional Frontier.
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

(** These checks concern the current tables, not lower bounds on what
    another method can prove. *)
Lemma sized:List.length Unconditional.numbers=813%nat.
Proof. vm_compute;reflexivity. Qed.
Lemma priced:Unconditional.count Unconditional.numbers=745%nat.
Proof. vm_compute;reflexivity. Qed.
Lemma incomplete:MeasuredPhase.scan Unconditional.fees Reduced.entry=None.
Proof. vm_compute;reflexivity. Qed.
Lemma with_five:Unconditional.count LoopPrice.numbers=794%nat.
Proof. vm_compute;reflexivity. Qed.
Lemma validation:MeasuredPhase.scan LoopPrice.fees Reduced.entry=Some LoopPrice.debit.
Proof. exact LoopPrice.counted. Qed.
Theorem full_table:
 TableGuard.separate->PruneSites.disjoint->FillCode.disjoint->PoolRelease.restored->
 times Allowances.frames LoopPrice.cap->LiveCost.book LoopPrice.fees.
Proof.
 intros A B C D E. refine (LivePhase.checked _ _ _ LoopPrice.labels).
 exact (Frontier.sufficient (Frontier.mask true true true true true)
   (conj (fun _=>A) (conj (fun _=>B) (conj (fun _=>C) (conj (fun _=>D) (fun _=>E)))))).
Qed.
