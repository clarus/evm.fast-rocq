From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0688 : list Row3 := [
 (469740,(1008,25958973));
 (470748,(324,25959015));
 (471072,(184,2417));
 (471256,(4304,35302));
 (475560,(900,26147923));
 (475584,(876,26147919));
 (476460,(1300,25993876));
 (477760,(72,18))].
Theorem raised0688 : forallb (test rates floorAt) rows0688 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0688 = true). Qed.
