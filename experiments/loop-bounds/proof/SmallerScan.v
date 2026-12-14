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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances MeterCall Quiet Rate Sweep Tables LocalRate Ledger MeasuredPhase InsertScan.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population LiveCost LiveCall LiveRate Boundaries LivePhase Euclidean DispatchScope.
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

Definition sites:= targets (2^448) (2^640) (2^640) (2^448) (2^46) 13 (12*2^256).
Definition numbers := Eval vm_compute in (LivePhase.vector sites).
Lemma labels : LivePhase.vector sites=numbers.
Proof. vm_cast_no_check (eq_refl numbers). Qed.
Definition fees := pricing numbers.
Definition debit := Eval vm_compute in (match MeasuredPhase.scan fees Reduced.entry with
 |Some b=>b|None=>0 end).
Theorem counted : MeasuredPhase.scan fees Reduced.entry=Some debit.
Proof. vm_cast_no_check (eq_refl (Some debit)). Qed.
Theorem validation :
 times Allowances.truncate (2^448) ->
 times Allowances.pop (2^640) ->
 times Allowances.encode (2^640) ->
 times Allowances.witness (2^448) ->
 times Allowances.frames (2^46) ->
 StageBudget phaseB debit.
Proof.
 intros A B C D E. assert (H:lives sites).
 { constructor;[exact A|constructor;[exact B|constructor;[exact C|constructor;[exact D|]]]].
   constructor;[exact E|constructor;[exact Euclidean.outer|constructor;[exact Euclidean.division|constructor]]]. }
 exact (LivePhase.validation_cost _ _ (LivePhase.checked _ _ H labels) counted).
Qed.
Set Printing Width 10000.
Eval vm_compute in debit.
