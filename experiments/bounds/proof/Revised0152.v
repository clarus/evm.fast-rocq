From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0152 : list Row3 := [
 (93672,(300,893));
 (93972,(268,942));
 (94012,(228,934));
 (94240,(412,103));
 (94652,(556,1318));
 (94924,(284,155));
 (95208,(420,88));
 (95584,(44,7))].
Theorem raised0152 : forallb (test rates floorAt) rows0152 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0152 = true). Qed.
