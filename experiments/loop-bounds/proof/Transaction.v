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
From Candidate.Round Require Import Mapped Charge Progress Meter MeterCall Stream Ledger Catalogue Counts Weights Four Classes Groups TinyWeights Bands Attach Wrapped MeasuredPhase.
From Candidate Require Import GasBilling FeeTable Reduced RollOption.
From Stdlib Require Import List.
Import ListNotations.
From Candidate.VisitBounds Require Import VisitCap InspectCap Follow Upstream.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).

From Candidate.Round Require Import LayerBound Threshold.
From InitE.InitE Require Import SubmissionModel NatE Challenge.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Finite SmartBudget EndToEnd SlimResult.
Local Opaque baselineSubmission route_for.
Theorem checked : top (limits txWeight) (routine guestFn_run_attempt) = Some ReachGuard.last.
Proof. vm_cast_no_check (eq_refl (Some ReachGuard.last)). Qed.
Theorem transactions_bound : StageBudget transactions ReachGuard.last.
Proof. exact (propagated _ _ checked). Qed.
Theorem discharged : StageBudget transactions (2^77).
Proof.
 intros i G s P k o e C M. eapply N.le_trans;[exact (transactions_bound _ G _ P _ _ _ C M)|].
 vm_compute;discriminate.
Qed.
Theorem claim :
 StageBudget frames (2^77)->StageBudget largeTurns (2^83)->StageBudget smallTurns (2^89)->
 Certificate (Finite.priced baselineSubmission LayerBound.price) (NatE.finite LayerBound.price).
Proof. intros F H S. exact (LayerBound.claim F discharged H S). Qed.
