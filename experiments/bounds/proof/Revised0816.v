From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0816 : list Row3 := [
 (620044,(6232,157331));
 (626276,(852,936));
 (626444,(684,864));
 (627128,(280,100));
 (627408,(2912,12678));
 (627440,(2880,12672));
 (630320,(268,56));
 (630348,(240,51))].
Theorem raised0816 : forallb (test rates floorAt) rows0816 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0816 = true). Qed.
