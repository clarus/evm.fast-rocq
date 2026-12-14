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
From Candidate.Round Require Import Mapped Charge Sweep Progress Meter Ledger Catalogue Board InsertScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FeeTable.
From Stdlib Require Import List.
Import ListNotations.

Definition tiny := collect observe_all FeeTable.ordering (start (fun _ _=>false) inserted).
Theorem tiny_ok : good tiny.
Proof. apply collect_ok,start_ok,inserted_ok. Qed.
Definition tinyVector := Eval vm_compute in (List.map (amounts tiny) planNames).
Lemma tinyChecked : List.map (amounts tiny) planNames=tinyVector.
Proof. vm_cast_no_check (eq_refl tinyVector). Qed.
Definition tinyFees := Sweep.lookup (List.combine planNames tinyVector).
Theorem tinyValid : valid (route tiny) tinyFees.
Proof. exact (snapshot_valid tiny planNames _ tiny_ok tinyChecked). Qed.
Set Printing Width 100000.
Set Printing Depth 100000.
Eval vm_compute in tinyVector.
