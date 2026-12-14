From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0824 : list Row3 := [
 (630588,(608,2861));
 (630644,(552,2849));
 (631196,(5916,8222));
 (633216,(3896,6590));
 (633952,(3160,5604));
 (634848,(2264,3030));
 (636452,(660,2644));
 (637112,(684,6631))].
Theorem raised0824 : forallb (test rates floorAt) rows0824 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0824 = true). Qed.
