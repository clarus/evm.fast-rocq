From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0520 : list Row3 := [
 (337432,(240,55944));
 (337672,(136,18));
 (337740,(68,9));
 (337808,(3212,491));
 (338188,(2832,247));
 (338200,(2820,244));
 (338312,(2708,219));
 (339556,(1464,155))].
Theorem raised0520 : forallb (test rates floorAt) rows0520 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0520 = true). Qed.
