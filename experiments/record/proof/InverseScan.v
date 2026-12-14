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
From Candidate.Round Require Import Mapped Charge Progress Sweep Meter Quiet Rate Tables PrimeScan InverseCost BlsInverse.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FeeTable.
From Stdlib Require Import List.
Import ListNotations.
Definition inversesStart :=
 freshPrice (freshPrice (withPrime) (strlit "modinv_bin") InverseCost.fee) (strlit "bls_fp_inv_raw") BlsInverse.fee.
Lemma inversesStart_ok : free inversesStart.
Proof. unfold inversesStart.
 apply Meter.insert;[|exact BlsInverse.cost].
 apply Meter.insert;[|exact InverseCost.cost].
 exact withPrime_ok.
Qed.

Definition inversesVector := Eval vm_compute in (List.map (sweep Rate.rate FeeTable.ordering inversesStart) planNames).
Lemma inversesChecked : List.map (sweep Rate.rate FeeTable.ordering inversesStart) planNames=inversesVector.
Proof. vm_cast_no_check (eq_refl inversesVector). Qed.
Definition inverses := Sweep.lookup (List.combine planNames inversesVector).
Lemma inverses_ok : free inverses.
Proof.
 eapply (Tables.record_menu Rate.rate FeeTable.ordering planNames inversesStart);[exact rate_ok|exact inversesStart_ok|].
 unfold snapshot. rewrite inversesChecked;reflexivity.
Qed.
Set Printing Width 100000.
Set Printing Depth 100000.
Eval vm_compute in inversesVector.
