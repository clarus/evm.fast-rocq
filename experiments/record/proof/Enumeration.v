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
From Candidate.Round Require Import Mapped Charge Meter RecordWeights Classes Bands.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FeeTable.
From Stdlib Require Import List.
Import ListNotations.
Definition live (n:N) := negb (n=?0).
Definition row (r:funname*list N) := (fst r,List.map live (snd r)).
Definition charged :=
 List.filter (fun r=>List.existsb (fun x=>x) (snd r))
 (List.map row (List.combine FeeTable.ordering RecordWeights.fees)).
Definition expected := [
 (strlit "htab_truncate",[true]);
 (strlit "_mpt_delete_node_body",[false;true]);
 (strlit "fq12_inv",[true;true;false;false]);
 (strlit "_node_rlp_fill",[true;false]);
 (strlit "_decode_witness_node_body",[true]);
 (strlit "run_frames",[true])].
Theorem sites : charged=expected.
Proof. vm_cast_no_check (eq_refl expected). Qed.
Theorem names : length FeeTable.ordering=813%nat /\ length RecordWeights.fees=813%nat.
Proof. split;vm_cast_no_check (eq_refl 813%nat). Qed.
Theorem count : length (List.filter live (List.concat RecordWeights.fees))=7%nat.
Proof. vm_cast_no_check (eq_refl 7%nat). Qed.
Theorem groups : number_of frameWeight=1 /\ number_of txWeight=1 /\ number_of large=11 /\ number_of small=239.
Proof. repeat split;reflexivity. Qed.
