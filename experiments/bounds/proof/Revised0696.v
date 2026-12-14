From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0696 : list Row3 := [
 (477832,(484,269943));
 (478316,(1796,52379721));
 (480112,(892,31527));
 (481004,(1416,52443385));
 (482420,(92,23));
 (482512,(720,2554));
 (482800,(432,2466));
 (483232,(280,614))].
Theorem raised0696 : forallb (test rates floorAt) rows0696 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0696 = true). Qed.
