From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0976 : list Row3 := [
 (881848,(1292,1917287));
 (883140,(3100,25902724));
 (886240,(4408,10339));
 (890648,(56,12));
 (890704,(60,13));
 (890764,(508,203981));
 (891272,(932,606023));
 (892204,(508,572611))].
Theorem raised0976 : forallb (test rates floorAt) rows0976 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0976 = true). Qed.
