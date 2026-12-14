From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0648 : list Row3 := [
 (417856,(2064,1923));
 (419920,(172,1960));
 (420092,(368,454));
 (420460,(168,1959));
 (420628,(388,427));
 (421016,(264,20878));
 (421280,(916,24381));
 (422196,(2680,25862))].
Theorem raised0648 : forallb (test rates floorAt) rows0648 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0648 = true). Qed.
