From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows1016 : list Row3 := [
 (915680,(612,326));
 (916292,(852,9971));
 (916616,(528,9737));
 (917144,(4488,2024));
 (921632,(316,9725));
 (921948,(8152,27850));
 (922284,(7816,25867));
 (923232,(6868,6699))].
Theorem raised1016 : forallb (test rates floorAt) rows1016 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows1016 = true). Qed.
