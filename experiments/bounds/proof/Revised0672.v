From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0672 : list Row3 := [
 (435888,(2024,2450));
 (437060,(852,912));
 (437912,(1692,1872));
 (439604,(1240,1496));
 (440844,(1220,1492));
 (442064,(2432,113628));
 (444496,(180,61));
 (444676,(3408,78164))].
Theorem raised0672 : forallb (test rates floorAt) rows0672 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0672 = true). Qed.
