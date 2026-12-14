From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0312 : list Row3 := [
 (230320,(64,12));
 (230384,(580,322));
 (230964,(124,25));
 (231024,(64,12));
 (231088,(256,50));
 (231280,(64,9));
 (231344,(444,349));
 (231788,(644,4031))].
Theorem raised0312 : forallb (test rates floorAt) rows0312 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0312 = true). Qed.
