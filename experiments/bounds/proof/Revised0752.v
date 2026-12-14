From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0752 : list Row3 := [
 (534860,(644,432));
 (535504,(260,79));
 (535532,(232,74));
 (535764,(4740,3639));
 (538744,(1760,1165));
 (540504,(524,214));
 (541028,(552,180));
 (541580,(328,110))].
Theorem raised0752 : forallb (test rates floorAt) rows0752 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0752 = true). Qed.
