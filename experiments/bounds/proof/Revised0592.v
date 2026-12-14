From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0592 : list Row3 := [
 (373684,(916,2621));
 (374600,(884,2387));
 (375484,(920,830));
 (376404,(764,587));
 (377168,(764,600));
 (377932,(764,587));
 (378696,(764,600));
 (379460,(764,591))].
Theorem raised0592 : forallb (test rates floorAt) rows0592 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0592 = true). Qed.
