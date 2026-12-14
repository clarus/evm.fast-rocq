From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0048 : list Row3 := [
 (9372,(360,272));
 (9676,(56,9));
 (9732,(72,14));
 (9736,(68,13));
 (9804,(16,3));
 (9820,(16,3));
 (9836,(292,92));
 (10048,(80,15))].
Theorem raised0048 : forallb (test rates floorAt) rows0048 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0048 = true). Qed.
