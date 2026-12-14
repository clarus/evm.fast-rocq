From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0920 : list Row3 := [
 (784500,(1608,227752));
 (785228,(880,227092));
 (786108,(1084,17826));
 (787192,(900,25549));
 (788092,(1164,17957));
 (789256,(784,36640));
 (790040,(660,228087));
 (790700,(384,265))].
Theorem raised0920 : forallb (test rates floorAt) rows0920 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0920 = true). Qed.
