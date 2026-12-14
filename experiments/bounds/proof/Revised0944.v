From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0944 : list Row3 := [
 (823916,(1784,2882846));
 (825700,(1620,3736709));
 (827320,(1960,67841));
 (829280,(10192,238444));
 (839472,(1412,17258));
 (839720,(1164,17198));
 (840884,(4816,120305));
 (841324,(4376,120036))].
Theorem raised0944 : forallb (test rates floorAt) rows0944 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0944 = true). Qed.
