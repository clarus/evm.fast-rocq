From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0328 : list Row3 := [
 (233672,(940,1773));
 (234612,(2352,5879));
 (236964,(2364,5964));
 (237044,(2284,5946));
 (239328,(292,5993));
 (239620,(568,6091));
 (240188,(876,6765));
 (241064,(896,180))].
Theorem raised0328 : forallb (test rates floorAt) rows0328 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0328 = true). Qed.
