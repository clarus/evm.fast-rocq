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
From Candidate.Round Require Import Mapped Charge Sweep Progress Meter Ledger Catalogue EncodeScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FeeTable.
From Stdlib Require Import List.
Import ListNotations.
Definition once := [
 strlit "validate_headers";strlit "header_hash";strlit "block_rlp_length";
 strlit "validate_header";strlit "is_valid_versioned_hashes";
 strlit "nodedb_build";strlit "compute_requests_hash";
 strlit "validate_block_access_list_gas_limit"].
Definition chosen f n := ((n<=?20000000000000) ||
 List.existsb (fun g=>bool_decide (g=f)) once)%bool.
Lemma snapshot_valid B fs v : good B -> List.map (amounts B) fs=v ->
 valid (route B) (Sweep.lookup (List.combine fs v)).
Proof. intros M <-. exact (reduce_ok fs B M). Qed.
Definition board := collect observe_all FeeTable.ordering (start chosen encoded).
Theorem board_ok : good board.
Proof. apply collect_ok,start_ok,encoded_ok. Qed.
Definition boardVector := Eval vm_compute in (List.map (amounts board) planNames).
Lemma boardChecked : List.map (amounts board) planNames=boardVector.
Proof. vm_cast_no_check (eq_refl boardVector). Qed.
Definition boardFees := Sweep.lookup (List.combine planNames boardVector).
Theorem boardValid : valid (route board) boardFees.
Proof. exact (snapshot_valid board planNames _ board_ok boardChecked). Qed.
Set Printing Width 100000.
Set Printing Depth 100000.
Eval vm_compute in boardVector.
