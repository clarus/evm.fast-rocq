From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0176 : list Row3 := [
 (99216,(136,22));
 (99256,(96,13));
 (99352,(132,25));
 (99368,(116,21));
 (99484,(404,174));
 (99888,(336,164));
 (100224,(236,886));
 (100460,(428,1025))].
Theorem raised0176 : forallb (test rates floorAt) rows0176 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0176 = true). Qed.
