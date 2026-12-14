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
From Candidate.Round Require Import Mapped Charge Progress Sweep Meter Quiet Rate Tables AccessList.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FeeTable.
From Stdlib Require Import List.
Import ListNotations.
Definition allowedStart :=
 freshPrice (freshPrice (newer) (strlit "htab_set") AccessList.setPrice) (strlit "validate_block_access_list_gas_limit") AccessList.fee.
Lemma allowedStart_ok : free allowedStart.
Proof. unfold allowedStart.
 apply Meter.insert;[|exact AccessList.cost].
 apply Meter.insert;[|exact AccessList.add].
 exact newer_ok.
Qed.

Definition allowedVector := Eval vm_compute in (List.map (sweep Rate.rate FeeTable.ordering allowedStart) planNames).
Lemma allowedChecked : List.map (sweep Rate.rate FeeTable.ordering allowedStart) planNames=allowedVector.
Proof. vm_cast_no_check (eq_refl allowedVector). Qed.
Definition allowed := Sweep.lookup (List.combine planNames allowedVector).
Lemma allowed_ok : free allowed.
Proof.
 eapply (Tables.record_menu Rate.rate FeeTable.ordering planNames allowedStart);[exact rate_ok|exact allowedStart_ok|].
 unfold snapshot. rewrite allowedChecked;reflexivity.
Qed.
Set Printing Width 100000.
Set Printing Depth 100000.
Eval vm_compute in allowedVector.
