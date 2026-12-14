From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0568 : list Row3 := [
 (362140,(668,365));
 (362808,(520,1311));
 (363328,(336,153));
 (363664,(708,328));
 (363988,(384,69));
 (364372,(96,20));
 (364468,(268,258));
 (364736,(268,248))].
Theorem raised0568 : forallb (test rates floorAt) rows0568 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0568 = true). Qed.
