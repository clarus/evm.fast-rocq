From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0784 : list Row3 := [
 (594980,(352,686));
 (595332,(760,541));
 (595584,(508,458));
 (596092,(1692,10891));
 (597784,(912,1642));
 (597812,(884,1637));
 (598696,(1404,3089));
 (598976,(1124,2861))].
Theorem raised0784 : forallb (test rates floorAt) rows0784 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0784 = true). Qed.
