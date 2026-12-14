From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0056 : list Row3 := [
 (10128,(144,122));
 (10272,(140,121));
 (10412,(44,8));
 (10416,(40,7));
 (10456,(196,205));
 (10652,(16,4));
 (10668,(4,1));
 (10672,(32,6))].
Theorem raised0056 : forallb (test rates floorAt) rows0056 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0056 = true). Qed.
