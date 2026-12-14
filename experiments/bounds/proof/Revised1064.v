From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows1064 : list Row3 := [
 (970044,(4760,210483592));
 (974804,(2620,315781549));
 (975796,(1628,315718831));
 (977424,(216,315781579));
 (977640,(216,315781609));
 (977856,(216,315781639));
 (978072,(216,315781669));
 (978288,(216,315781699))].
Theorem raised1064 : forallb (test rates floorAt) rows1064 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows1064 = true). Qed.
