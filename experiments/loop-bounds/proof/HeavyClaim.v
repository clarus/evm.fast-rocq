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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population LiveCost LiveCall LiveRate Boundaries LivePhase Euclidean DispatchScope SmallerScan StackMap FrameCode FrameFields FrameContract FrameVisits FrameChain FrameRefund GradeTable Epilogue SmallerClaim TrimTurns PruneBound FillBound WitnessBound FrameStarted StartResult FinishAction LoopPrice PoolRelease PoolAll FrameClaims DispatchCount HeapBound HeavyRates ClassFollow .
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

Definition fuel := 2^28.
Definition tx := HeapBound.limit.
Definition total := (tx+6)*fuel.
Definition heavy := 7545877695360164857153100.
Definition tariffs := [(DispatchCount.block,tx);(Allowances.frames,fuel)].
Theorem tx_exact : StageBudget LayerBound.transactions tx.
Proof.
 refine (ClassFollow.sound observe_all [(DispatchCount.block,tx)] txWeight _ _ _).
 - constructor;[exact HeapBound.transactions|constructor].
 - vm_cast_no_check (eq_refl (Some tx)).
Qed.
Lemma turns : times Allowances.frames fuel->StageBudget LayerBound.frames total.
Proof.
 intros M. refine (ClassFollow.sound observe_all tariffs frameWeight _ _ _).
 - constructor;[exact HeapBound.transactions|]. constructor;[exact M|constructor].
 - vm_cast_no_check (eq_refl (Some total)).
Qed.
Lemma calculated :HeavyRates.count tx fuel=Some heavy.
Proof. vm_compute;reflexivity. Qed.
Theorem large : times Allowances.frames fuel->StageBudget LayerBound.largeTurns heavy.
Proof. exact (HeavyRates.enough tx fuel heavy calculated HeapBound.transactions). Qed.
Definition price := Eval vm_compute in (LayerBound.estimate total tx heavy (2^89)).
Theorem claim : times Allowances.frames fuel->StageBudget LayerBound.smallTurns (2^89)->
 Certificate (Finite.priced baselineSubmission price) (NatE.finite price).
Proof.
 intros F S. assert (B:LayerBound.estimate total tx heavy (2^89)=price) by (vm_cast_no_check (eq_refl price)).
 rewrite <-B. exact (LayerBound.sufficient total tx heavy (2^89) (turns F) tx_exact (large F) S).
Qed.
Theorem guards Q:FrameClaims.rules Q->StartResult.rules Q fuel->StageBudget LayerBound.smallTurns (2^89)->
 Certificate (Finite.priced baselineSubmission price) (NatE.finite price).
Proof. intros M U. apply claim. exact (FrameStarted.bound _ fuel ltac:(unfold fuel;lia) (FrameClaims.laws _ M) U). Qed.
Theorem improves : heavy<2^83 /\ price<SmallerClaim.target /\ price<referenceK.
Proof. repeat split;vm_compute;reflexivity. Qed.
Set Printing Width 10000.
Eval vm_compute in (total,heavy,price).
