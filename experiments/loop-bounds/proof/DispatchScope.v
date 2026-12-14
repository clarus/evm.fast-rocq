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
From Candidate.VisitBounds Require Import Completion Unpack VisitCap Seen Successor Population InspectCap Boundaries EntryScope ClassRates ClassFollow DispatchCount.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).
From Candidate.Round Require Import Syntax Allowances.
Implicit Types (r z:option (panSem.result 64)).
Implicit Types (A:Sample) (e:exp 64).
Implicit Types (xs:list instance).

From Candidate.Round Require Import LayerBound.
From InitE.InitE Require Import SubmissionModel NatE Challenge.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Finite.
Local Opaque baselineSubmission route_for.
Definition budget := (slots 16 + 6)*frame_cap.
Lemma arithmetic : budget=136801052221042686164992 /\ budget<=2^77.
Proof. split;vm_compute;[reflexivity|discriminate]. Qed.
Lemma counted : ClassFollow.result observe_all tariffs frameWeight=Some budget.
Proof. vm_cast_no_check (eq_refl (Some budget)). Qed.
Theorem allowance : times Allowances.frames frame_cap ->
 StageBudget LayerBound.frames budget.
Proof.
 intros M. refine (ClassFollow.sound observe_all tariffs frameWeight _ _ counted).
 constructor;[exact span|]. constructor;[exact M|constructor].
Qed.
Theorem frames : times Allowances.frames frame_cap ->
 StageBudget LayerBound.frames (2^77).
Proof.
 intros H i G s P k o e C M. eapply N.le_trans;[exact (allowance H _ G _ P _ _ _ C M)|apply arithmetic].
Qed.
Theorem tx_counted : ClassFollow.result observe_all [(block,slots 16)] txWeight=Some (slots 16).
Proof. vm_cast_no_check (eq_refl (Some (slots 16))). Qed.
Theorem transactions : StageBudget LayerBound.transactions (slots 16).
Proof.
 refine (ClassFollow.sound observe_all [(block,slots 16)] txWeight _ _ tx_counted).
 constructor;[exact span|constructor].
Qed.
