From Galette Require Import Base.
From InitE.Compilation Require Import FrontendWords.
From Candidate Require Import BatchBasis.
Open Scope N_scope.

Definition before := Eval vm_compute in List.firstn 32 (List.skipn 476 FrontendWords.words).
Definition after := Eval vm_compute in batch before.
Theorem checked : batch before = after.
Proof. vm_cast_no_check (eq_refl after). Qed.
