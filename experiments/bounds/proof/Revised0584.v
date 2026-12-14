From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0584 : list Row3 := [
 (367420,(764,571));
 (368184,(764,1221));
 (368948,(764,575));
 (369712,(764,1442));
 (370476,(764,1681));
 (371240,(764,1444));
 (372004,(764,1682));
 (372768,(916,770))].
Theorem raised0584 : forallb (test rates floorAt) rows0584 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0584 = true). Qed.
