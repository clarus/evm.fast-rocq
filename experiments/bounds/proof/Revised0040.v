From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0040 : list Row3 := [
 (8092,(120,30));
 (8212,(56,14));
 (8268,(152,38));
 (8420,(140,73));
 (8560,(48,12));
 (8608,(272,81));
 (8880,(48,12));
 (8928,(444,87))].
Theorem raised0040 : forallb (test rates floorAt) rows0040 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0040 = true). Qed.
