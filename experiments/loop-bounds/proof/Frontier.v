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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population LiveCost LiveCall LiveRate Boundaries LivePhase Euclidean DispatchScope SmallerScan StackMap FrameCode FrameFields FrameContract FrameVisits FrameChain FrameRefund GradeTable Epilogue SmallerClaim TrimTurns PruneBound FillBound WitnessBound FrameStarted StartResult FinishAction LoopPrice PoolRelease PoolAll FrameClaims DispatchCount HeapBound HeavyRates ClassFollow AccountMap RootStart RootPrologue RootPrefix RootClose PrologueCode RootInputs SmallResult HeavyClaim NativeDispatch OpcodeTree OpcodeRange Grade TableGuard PruneSites FillCode EuclidSites Unconditional.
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

(** Contributions of individual remaining loop families to the live fee table.
    Each switch activates one checked theorem under its stated premise. *)
Record switches:={trim:bool; prune:bool; fill:bool; decode:bool; frames:bool}.
Definition need cfg:=(trim cfg=true->TableGuard.separate) /\
 (prune cfg=true->PruneSites.disjoint) /\
 (fill cfg=true->FillCode.disjoint) /\
 (decode cfg=true->PoolRelease.restored) /\
 (frames cfg=true->times Allowances.frames LoopPrice.cap).
Definition pick (b:bool) (x:instance) xs:=if b then x::xs else xs.
Definition sites cfg:=
 pick (trim cfg) (Allowances.truncate,2^64-1)
 (pick (prune cfg) (Allowances.pop,777623949)
 (pick (fill cfg) (Allowances.encode,1296039914)
 (pick (decode cfg) (Allowances.witness,WitnessBound.limit)
 (pick (frames cfg) (Allowances.frames,LoopPrice.cap)
 [(Allowances.euclidean,13);(Allowances.division,12*2^256)])))).
Lemma choose (b:bool) p n xs:(b=true->times p n)->Population.lives xs->Population.lives (pick b (p,n) xs).
Proof. destruct b;intros M H;[constructor;[exact (M eq_refl)|exact H]|exact H]. Qed.
Theorem sufficient cfg:need cfg->Population.lives (sites cfg).
Proof.
 intros (A&B&C&D&E). unfold sites.
 apply choose;[intro X;exact (TrimTurns.limit (A X))|].
 apply choose;[intro X;exact (PruneBound.limit (B X))|].
 apply choose;[intro X;exact (FillBound.limit (C X))|].
 apply choose;[intro X;exact (WitnessBound.cost (PoolAll.witness (D X)))|].
 apply choose;[exact E|]. constructor;[exact Euclidean.outer|constructor;[exact Euclidean.division|constructor]].
Qed.
Theorem eligible cfg:need cfg->LiveCost.book (LivePhase.pricing (LivePhase.vector (sites cfg))).
Proof. intros M;exact (LivePhase.checked _ _ (sufficient _ M) eq_refl). Qed.
Definition row cfg:=let ds:=LivePhase.vector (sites cfg) in
 (Unconditional.count ds,MeasuredPhase.scan (LivePhase.pricing ds) Reduced.entry).
Definition mask (a b c d e:bool):={|trim:=a;prune:=b;fill:=c;decode:=d;frames:=e|}.
Set Printing Width 10000.
Eval vm_compute in (row (mask false false false false false)).
Eval vm_compute in (row (mask true false false false false)).
Eval vm_compute in (row (mask false true false false false)).
Eval vm_compute in (row (mask false false true false false)).
Eval vm_compute in (row (mask false false false true false)).
Eval vm_compute in (row (mask false false false false true)).
Eval vm_compute in (row (mask false true true true true)).
Eval vm_compute in (row (mask true false true true true)).
Eval vm_compute in (row (mask true true false true true)).
Eval vm_compute in (row (mask true true true false true)).
Eval vm_compute in (row (mask true true true true false)).
Eval vm_compute in (row (mask true true true true true)).
