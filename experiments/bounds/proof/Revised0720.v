From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0720 : list Row3 := [
 (524296,(124,16));
 (524420,(92,12));
 (524512,(2004,434));
 (524544,(1972,428));
 (524756,(1760,405));
 (526516,(1512,1324));
 (526708,(1320,1278));
 (527736,(292,64))].
Theorem raised0720 : forallb (test rates floorAt) rows0720 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0720 = true). Qed.
