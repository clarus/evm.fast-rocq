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
From Candidate.Round Require Import Mapped Charge Progress Sweep Octets Scan Static Nibbles Compressions SmallLoops.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FeeTable.
From Stdlib Require Import List.
Import ListNotations.
Definition misc :=
 freshPrice (freshPrice (freshPrice (freshPrice (freshPrice (freshPrice (freshPrice (freshPrice (freshPrice (blocks) (strlit "key_to_nibbles") nibbleTicks) (strlit "nibble_list_to_compact") (slots 1)) (strlit "common_prefix_length") (1+slots 1)) (strlit "rlp_be_len") 8) (strlit "keccak256") kPrice) (strlit "sha256") sPrice) (strlit "ripemd160") rPrice) (strlit "add_to_bloom") bloomTicks) (strlit "rlp_read_length") lengthTicks.
Lemma misc_ok : menu misc.
Proof. unfold misc.
 apply insert;[|exact length_price].
 apply insert;[|exact bloom].
 apply insert;[|exact r_cost].
 apply insert;[|exact s_cost].
 apply insert;[|exact k_cost].
 apply insert;[|exact Octets.cost].
 apply insert;[|exact prefix_cost].
 apply insert;[|exact compact_cost].
 apply insert;[|exact key_cost].
 exact blocks_ok.
Qed.

Definition updatedVector := Eval vm_compute in (List.map (sweep static FeeTable.ordering misc) planNames).
Lemma updatedChecked : List.map (sweep static FeeTable.ordering misc) planNames=updatedVector.
Proof. vm_cast_no_check (eq_refl updatedVector). Qed.
Definition updated := lookup (List.combine planNames updatedVector).
Lemma updated_ok : menu updated.
Proof.
 eapply (record_menu static FeeTable.ordering planNames misc);[exact static_sound|exact misc_ok|].
 unfold snapshot. rewrite updatedChecked;reflexivity.
Qed.
Set Printing Width 100000.
Set Printing Depth 100000.
Eval vm_compute in updatedVector.
