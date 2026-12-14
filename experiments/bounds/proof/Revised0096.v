From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0096 : list Row3 := [
 (20304,(960,68));
 (20480,(784,55));
 (20772,(492,36));
 (21108,(156,27));
 (21148,(116,24));
 (21264,(804,610));
 (21824,(244,424));
 (21896,(172,395))].
Theorem raised0096 : forallb (test rates floorAt) rows0096 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0096 = true). Qed.
