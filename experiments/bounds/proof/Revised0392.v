From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0392 : list Row3 := [
 (271732,(4516,47671));
 (276248,(168,47699));
 (276416,(8,2));
 (276424,(24,6));
 (276448,(8,2));
 (276456,(24,6));
 (276480,(16,4));
 (276496,(24,6))].
Theorem raised0392 : forallb (test rates floorAt) rows0392 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0392 = true). Qed.
