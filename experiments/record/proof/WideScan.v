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
From Candidate.Round Require Import Mapped Charge Progress Sweep Meter Quiet Rate Tables InsertScan Allowances LocalRate.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FeeTable.
From Stdlib Require Import List.
Import ListNotations.
Definition sites:= targets (2^448) (2^640) (2^640) (2^448) (2^352) (2^128) (2^272).
Definition todo := List.filter (fun f=>match inserted f with None=>true|_=>false end) FeeTable.ordering.
Definition vector := Eval vm_compute in (List.map (sweep (LocalRate.fee sites) todo inserted) planNames).
Lemma checked : List.map (sweep (LocalRate.fee sites) todo inserted) planNames=vector.
Proof. vm_cast_no_check (eq_refl vector). Qed.
Definition fees := Sweep.lookup (List.combine planNames vector).
Theorem all : sufficient sites -> Quiet.free fees.
Proof.
 intros A. eapply (Tables.record_menu (LocalRate.fee sites) todo planNames inserted);
 [exact (LocalRate.priced _ A)|exact inserted_ok|].
 unfold snapshot. rewrite checked;reflexivity.
Qed.
Set Printing Width 1000000.
Set Printing Depth 1000000.
Eval vm_compute in (fees (strlit "verify_stateless_new_payload")).
Eval vm_compute in vector.
