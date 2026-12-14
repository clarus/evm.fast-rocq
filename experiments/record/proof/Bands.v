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
From Candidate.Round Require Import Mapped Charge Progress Meter Stream Ledger Catalogue Counts Weights Four Classes Groups TinyBoard InsertScan TinyDispatch TinyWeights.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FeeTable.
From Stdlib Require Import List.
Import ListNotations.
Definition route_for f:=grouped observe_all f FeeTable.ordering origin blank.
Lemma checked : Groups.fits fees=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem stratified : Four.less outer (route_for frameWeight) (route_for txWeight)
 (route_for large) (route_for small).
Proof.
 unfold outer,route_for. apply (Groups.initial observe_all FeeTable.ordering (fun _ _=>false) inserted).
 fold origin;rewrite TinyWeights.checked;exact checked.
Qed.
Definition identified (f:N->N) :=
 List.map fst (List.filter (fun row=>List.existsb (fun n=>f n=?1) (snd row))
 (List.combine FeeTable.ordering fees)).
Theorem frame_only : identified frameWeight=[strlit "run_frames"].
Proof. vm_cast_no_check (eq_refl [strlit "run_frames"]). Qed.
Theorem tx_only : identified txWeight=[strlit "execute_block"].
Proof. vm_cast_no_check (eq_refl [strlit "execute_block"]). Qed.
Definition heavy := [
 strlit "fp12_pow_absx";strlit "g1_mul";strlit "g2_mul";strlit "pair_miller_loop";
 strlit "bls_g1_msm_exec";strlit "bls_g2_msm_exec";strlit "bls_pairing_exec";
 strlit "ecp_mul";strlit "bn254_miller_raw";strlit "bn254_pairing_check";strlit "set_delegation"].
Theorem large_only : identified large=heavy.
Proof. vm_cast_no_check (eq_refl heavy). Qed.
Definition number_of (f:N->N) := List.fold_left N.add (List.map f (List.concat fees)) 0.
Eval vm_compute in (number_of frameWeight,number_of txWeight,number_of large,number_of small).
