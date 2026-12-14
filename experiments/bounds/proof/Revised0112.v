From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0112 : list Row3 := [
 (26312,(156,33));
 (26468,(460,72));
 (26928,(148,103));
 (27076,(1348,1713));
 (27396,(1028,1578));
 (28424,(244,52));
 (28668,(244,52));
 (28912,(608,225))].
Theorem raised0112 : forallb (test rates floorAt) rows0112 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0112 = true). Qed.
