From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0344 : list Row3 := [
 (245272,(980,887));
 (246252,(2308,1461));
 (246316,(2244,1447));
 (248560,(900,646));
 (248600,(860,638));
 (249460,(468,436));
 (249928,(2140,799));
 (249988,(2080,786))].
Theorem raised0344 : forallb (test rates floorAt) rows0344 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0344 = true). Qed.
