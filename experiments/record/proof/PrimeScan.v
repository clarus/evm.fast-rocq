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
From Candidate.Round Require Import Mapped Charge Progress Sweep Meter Quiet Rate Tables PrimeCost TrieCost MergeScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FeeTable.
From Stdlib Require Import List.
Import ListNotations.
Definition withPrimeStart :=
 freshPrice (freshPrice (freshPrice (merged) (strlit "p256_fp_mul") PrimeCost.fee) (strlit "p256_fp_sqr") PrimeCost.fee) (strlit "trie_walk") TrieCost.fee.
Lemma withPrimeStart_ok : free withPrimeStart.
Proof. unfold withPrimeStart.
 apply Meter.insert;[|exact TrieCost.cost].
 apply Meter.insert;[|exact PrimeCost.square].
 apply Meter.insert;[|exact PrimeCost.mul].
 exact merged_ok.
Qed.

Definition withPrimeVector := Eval vm_compute in (List.map (sweep Rate.rate FeeTable.ordering withPrimeStart) planNames).
Lemma withPrimeChecked : List.map (sweep Rate.rate FeeTable.ordering withPrimeStart) planNames=withPrimeVector.
Proof. vm_cast_no_check (eq_refl withPrimeVector). Qed.
Definition withPrime := Sweep.lookup (List.combine planNames withPrimeVector).
Lemma withPrime_ok : free withPrime.
Proof.
 eapply (Tables.record_menu Rate.rate FeeTable.ordering planNames withPrimeStart);[exact rate_ok|exact withPrimeStart_ok|].
 unfold snapshot. rewrite withPrimeChecked;reflexivity.
Qed.
Set Printing Width 100000.
Set Printing Depth 100000.
Eval vm_compute in withPrimeVector.
