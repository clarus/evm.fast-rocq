From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0528 : list Row3 := [
 (340168,(852,131));
 (341020,(292,863));
 (341312,(11484,5473));
 (341780,(11016,4304));
 (342484,(10312,1224));
 (345488,(7308,3683));
 (346020,(6776,3149));
 (347104,(5692,2338))].
Theorem raised0528 : forallb (test rates floorAt) rows0528 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0528 = true). Qed.
