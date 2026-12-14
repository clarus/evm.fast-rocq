From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0304 : list Row3 := [
 (223872,(244,166));
 (224116,(2776,3054));
 (226892,(312,267));
 (227204,(2016,17842));
 (229220,(12,3));
 (229232,(928,2559));
 (230160,(224,38));
 (230164,(220,37))].
Theorem raised0304 : forallb (test rates floorAt) rows0304 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0304 = true). Qed.
