From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0104 : list Row3 := [
 (22068,(1108,868));
 (23176,(144,898));
 (23320,(152,900));
 (23472,(20,40));
 (23492,(608,1137));
 (24100,(608,1138));
 (24708,(520,175));
 (25228,(1084,2026))].
Theorem raised0104 : forallb (test rates floorAt) rows0104 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0104 = true). Qed.
