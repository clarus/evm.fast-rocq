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
From Candidate.Round Require Import Mapped Charge Progress Meter Stream Ledger Catalogue Scale Counts Weights SparseBoard InverseScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FeeTable.
From Stdlib Require Import List.
Import ListNotations.
Definition origin := start (fun _ _=>true) inverses.
Definition fees := Eval vm_compute in (Weights.rows all_counters FeeTable.ordering origin).
Lemma checked : Weights.rows all_counters FeeTable.ordering origin=fees.
Proof. vm_cast_no_check (eq_refl fees). Qed.
Definition ceiling := Eval vm_compute in List.fold_left N.max (List.concat fees) 0.
Theorem fits : Weights.fits ceiling fees=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Definition units := Weights.unit_route all_counters FeeTable.ordering origin blank.
Theorem smaller : Scale.less ceiling (route sparse) units.
Proof.
 apply (Weights.initial all_counters ceiling FeeTable.ordering (fun _ _=>true) inverses).
 fold origin;rewrite checked;exact fits.
Qed.
Set Printing Width 1000000.
Set Printing Depth 1000000.
Eval vm_compute in ceiling.
Eval vm_compute in fees.
