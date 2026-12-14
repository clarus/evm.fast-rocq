From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows1072 : list Row3 := [
 (978504,(216,315781729));
 (978720,(216,315781759));
 (978936,(204,315781792))].
Theorem raised1072 : forallb (test rates floorAt) rows1072 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows1072 = true). Qed.
