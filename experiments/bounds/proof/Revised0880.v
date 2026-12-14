From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0880 : list Row3 := [
 (734100,(692,539));
 (734792,(692,531));
 (735484,(544,438));
 (736028,(8,541));
 (736036,(340,234));
 (736376,(3048,26662));
 (739424,(1452,17629));
 (740876,(632,518))].
Theorem raised0880 : forallb (test rates floorAt) rows0880 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0880 = true). Qed.
