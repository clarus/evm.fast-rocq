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
From Candidate.Round Require Import Mapped Charge Sweep Progress Meter Ledger Catalogue Board InverseScan DeletePrice.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FeeTable.
From Stdlib Require Import List.
Import ListNotations.

Definition finalBook := collect refined FeeTable.ordering (start (fun _ _=>true) inverses).
Theorem finalBook_ok : good finalBook.
Proof. apply collect_ok,start_ok,inverses_ok. Qed.
Definition finalBookVector := Eval vm_compute in (List.map (amounts finalBook) planNames).
Lemma finalBookChecked : List.map (amounts finalBook) planNames=finalBookVector.
Proof. vm_cast_no_check (eq_refl finalBookVector). Qed.
Definition finalBookFees := Sweep.lookup (List.combine planNames finalBookVector).
Theorem finalBookValid : valid (route finalBook) finalBookFees.
Proof. exact (snapshot_valid finalBook planNames _ finalBook_ok finalBookChecked). Qed.
Set Printing Width 100000.
Set Printing Depth 100000.
Eval vm_compute in finalBookVector.
