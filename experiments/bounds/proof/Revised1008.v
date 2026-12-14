From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows1008 : list Row3 := [
 (910720,(72,14));
 (910792,(1388,1114));
 (910840,(1340,1104));
 (911144,(1036,843));
 (912180,(1196,4566));
 (913376,(920,369));
 (914296,(1220,1152));
 (915516,(776,524))].
Theorem raised1008 : forallb (test rates floorAt) rows1008 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows1008 = true). Qed.
