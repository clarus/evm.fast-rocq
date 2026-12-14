From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0008 : list Row3 := [
 (940,(60,11));
 (1000,(820,316642023));
 (1820,(2880,316641818));
 (4700,(172,37));
 (4872,(96,24));
 (4968,(424,163));
 (5392,(20,5));
 (5412,(28,7))].
Theorem raised0008 : forallb (test rates floorAt) rows0008 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0008 = true). Qed.
