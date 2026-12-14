From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0736 : list Row3 := [
 (531868,(96,19));
 (531876,(88,17));
 (531964,(220,37));
 (531980,(204,33));
 (532024,(160,29));
 (532052,(132,22));
 (532184,(2676,351));
 (532264,(2596,81))].
Theorem raised0736 : forallb (test rates floorAt) rows0736 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0736 = true). Qed.
