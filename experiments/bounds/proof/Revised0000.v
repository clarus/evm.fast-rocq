From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0000 : list Row3 := [
 (0,(756,188));
 (756,(8,2));
 (764,(8,2));
 (772,(40,9));
 (812,(36,9));
 (848,(152,19));
 (868,(132,14));
 (880,(120,11))].
Theorem raised0000 : forallb (test rates floorAt) rows0000 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0000 = true). Qed.
