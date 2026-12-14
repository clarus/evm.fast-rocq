From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0424 : list Row3 := [
 (287128,(16,15384));
 (287144,(16,15384));
 (287160,(16,15384));
 (287176,(16,15384));
 (287192,(16,15384));
 (287208,(16,15384));
 (287224,(744,241));
 (287968,(3288,61942))].
Theorem raised0424 : forallb (test rates floorAt) rows0424 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0424 = true). Qed.
