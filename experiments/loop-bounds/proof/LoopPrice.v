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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population LiveCost LiveCall LiveRate Boundaries LivePhase Euclidean DispatchScope SmallerScan StackMap FrameCode FrameFields FrameContract FrameVisits FrameChain FrameRefund GradeTable Epilogue SmallerClaim TrimTurns PruneBound FillBound WitnessBound.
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


Definition cap := 2^65+1.
Definition sites:= targets (2^64-1) 777623949 1296039914 WitnessBound.limit cap 13 (12*2^256).
Definition numbers := Eval vm_compute in (LivePhase.vector sites).
Lemma labels : LivePhase.vector sites=numbers.
Proof. vm_cast_no_check (eq_refl numbers). Qed.
Definition fees := pricing numbers.
Definition debit := Eval vm_compute in (match MeasuredPhase.scan fees Reduced.entry with
 |Some b=>b|None=>0 end).
Theorem counted : MeasuredPhase.scan fees Reduced.entry=Some debit.
Proof. vm_cast_no_check (eq_refl (Some debit)). Qed.
Definition price := Eval vm_compute in (price4 (Bridge.paid+debit)).
Lemma fits :price<SmallerClaim.price /\ price<10^295.
Proof. split;vm_compute;reflexivity. Qed.
Theorem validation :
 TableGuard.separate -> PruneSites.disjoint -> FillCode.disjoint -> WitnessBound.initial ->
 times Allowances.frames cap -> StageBudget phaseB debit.
Proof.
 intros A B C D E. assert (H:lives sites).
 { constructor;[exact (TrimTurns.limit A)|constructor;[exact (PruneBound.limit B)|constructor;[exact (FillBound.limit C)|constructor;[exact (WitnessBound.cost D)|]]]].
   constructor;[exact E|constructor;[exact Euclidean.outer|constructor;[exact Euclidean.division|constructor]]]. }
 exact (LivePhase.validation_cost _ _ (LivePhase.checked _ _ H labels) counted).
Qed.
Theorem claim :
 TableGuard.separate -> PruneSites.disjoint -> FillCode.disjoint -> WitnessBound.initial ->
 times Allowances.frames cap ->
 Certificate (Finite.priced baselineSubmission price) (NatE.finite price).
Proof.
 intros A B C D E.
 assert (K:price4 (Bridge.paid+debit)=price) by (vm_cast_no_check (eq_refl price)).
 rewrite <-K. apply Bridge.from_validation. exact (validation A B C D E).
Qed.
Set Printing Width 10000.
Eval vm_compute in debit.
Eval vm_compute in price.
