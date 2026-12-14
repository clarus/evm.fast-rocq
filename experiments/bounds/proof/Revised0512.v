From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0512 : list Row3 := [
 (332544,(408,115));
 (332588,(364,106));
 (332952,(348,360));
 (333300,(636,819));
 (333936,(3496,37698));
 (333996,(3436,37685));
 (336016,(1416,37403));
 (336212,(1220,37343))].
Theorem raised0512 : forallb (test rates floorAt) rows0512 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0512 = true). Qed.
