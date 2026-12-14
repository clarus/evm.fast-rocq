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
From Candidate.Round Require Import Mapped Charge Sweep Progress Meter Ledger Catalogue Board MergeScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FeeTable.
From Stdlib Require Import List.
Import ListNotations.
Definition retain (c:N) f n := ((n<=?c) || List.existsb (fun g=>bool_decide (g=f)) once)%bool.
Definition light := collect observe_all FeeTable.ordering (start (retain 100000) merged).
Theorem light_ok : good light.
Proof. apply collect_ok,start_ok,merged_ok. Qed.
Definition lightVector := Eval vm_compute in (List.map (amounts light) planNames).
Lemma lightChecked : List.map (amounts light) planNames=lightVector.
Proof. vm_cast_no_check (eq_refl lightVector). Qed.
Definition lightFees := Sweep.lookup (List.combine planNames lightVector).
Theorem lightValid : valid (route light) lightFees.
Proof. exact (snapshot_valid light planNames _ light_ok lightChecked). Qed.
Set Printing Width 100000.
Set Printing Depth 100000.
Eval vm_compute in lightVector.
