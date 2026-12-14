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
From Candidate.Round Require Import Mapped Charge Progress Sweep Static Calibrate RlpHeader WalkCost EntireWalk RlpPrices.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FeeTable.
From Stdlib Require Import List.
Import ListNotations.
Definition parsedStart :=
 freshPrice (freshPrice (freshPrice (updated) (strlit "rlp_item_header") 12) (strlit "_rlp_validate_items_body") WalkCost.ceiling) (strlit "rlp_list_count") RlpPrices.countTicks.
Lemma parsedStart_ok : menu parsedStart.
Proof. unfold parsedStart.
 apply insert;[|exact RlpPrices.priced_count].
 apply insert;[|exact EntireWalk.priced].
 apply insert;[|exact RlpHeader.price].
 exact updated_ok.
Qed.

Definition parsedVector := Eval vm_compute in (List.map (sweep static FeeTable.ordering parsedStart) planNames).
Lemma parsedChecked : List.map (sweep static FeeTable.ordering parsedStart) planNames=parsedVector.
Proof. vm_cast_no_check (eq_refl parsedVector). Qed.
Definition parsed := lookup (List.combine planNames parsedVector).
Lemma parsed_ok : menu parsed.
Proof.
 eapply (record_menu static FeeTable.ordering planNames parsedStart);[exact static_sound|exact parsedStart_ok|].
 unfold snapshot. rewrite parsedChecked;reflexivity.
Qed.
Set Printing Width 100000.
Set Printing Depth 100000.
Eval vm_compute in parsedVector.
