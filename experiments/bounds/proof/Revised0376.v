From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0376 : list Row3 := [
 (265304,(572,719));
 (265876,(272,1265));
 (266148,(180,1299));
 (266328,(256,1312));
 (266540,(44,7));
 (266584,(188,1255));
 (266772,(216,1258));
 (266988,(228,1259))].
Theorem raised0376 : forallb (test rates floorAt) rows0376 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0376 = true). Qed.
