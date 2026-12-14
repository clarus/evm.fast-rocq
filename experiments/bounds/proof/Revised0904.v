From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0904 : list Row3 := [
 (755564,(656,787));
 (756220,(1796,745190));
 (758016,(8,745192));
 (758024,(280,1539));
 (758304,(1532,1317752));
 (759836,(1544,135049));
 (761380,(1512,1491434));
 (762076,(816,1490474))].
Theorem raised0904 : forallb (test rates floorAt) rows0904 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0904 = true). Qed.
