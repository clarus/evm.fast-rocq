From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0504 : list Row3 := [
 (327504,(472,6094));
 (327696,(280,342));
 (327976,(324,6126));
 (328300,(140,5742));
 (328440,(436,12094));
 (328876,(468,24684));
 (329344,(1600,15488));
 (330944,(1600,28025))].
Theorem raised0504 : forallb (test rates floorAt) rows0504 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0504 = true). Qed.
