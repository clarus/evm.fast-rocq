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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population LiveCost LiveCall LiveRate Boundaries LivePhase Euclidean DispatchScope EuclidSites.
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

(** No assumptions about the frame stack, the table representation, the
    scratch mark or the polynomial field. The sweep may still return None. *)
Definition numbers := Eval vm_compute in (LivePhase.vector EuclidSites.sites).
Lemma computed:LivePhase.vector EuclidSites.sites=numbers.
Proof. vm_cast_no_check (eq_refl numbers). Qed.
Definition fees:=LivePhase.pricing numbers.
Theorem book:LiveCost.book fees.
Proof. exact (LivePhase.checked _ _ Euclidean.all computed). Qed.
Definition count ds:=List.length (List.filter (fun v:option N=>match v with Some _=>true|_=>false end) ds).
Definition inverse:= Eval vm_compute in
 match fees (strlit "fq12_inv") with Some n=>n|None=>0 end.
Theorem bounded:LiveCost.named (strlit "fq12_inv") inverse.
Proof.
 apply book. vm_cast_no_check (eq_refl (Some inverse)).
Qed.
Set Printing Width 1000000.
Set Printing Depth 1000000.
Eval vm_compute in (count numbers,inverse).
Eval vm_compute in numbers.
