From Galette Require Import Base.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.coretypes Require Import pair.
From Candidate Require Import RawStatic Stack RawCalls.
Open Scope N_scope.
Definition code0 := snd (snd (snd stackResult)).
Definition extra := Eval vm_compute in anomalous code0.
Set Printing Depth 1000000.
Set Printing Width 1000.
Eval vm_compute in extra.
Lemma extra_eq : anomalous code0 = extra.
Proof. vm_cast_no_check (eq_refl extra). Qed.
Lemma distinct : ALL_DISTINCT (MAP FST code0) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma raw_noalloc : forallb no_alloc rawCalls = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
