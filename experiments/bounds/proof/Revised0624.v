From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0624 : list Row3 := [
 (399204,(444,436));
 (399648,(124,31));
 (399772,(408,142));
 (400180,(60,13));
 (400240,(80,15));
 (400320,(636,507));
 (400956,(608,215));
 (401564,(736,225))].
Theorem raised0624 : forallb (test rates floorAt) rows0624 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0624 = true). Qed.
