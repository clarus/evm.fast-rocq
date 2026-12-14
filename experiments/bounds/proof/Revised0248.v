From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0248 : list Row3 := [
 (175528,(536,16750));
 (176064,(852,16390));
 (176632,(284,7533));
 (176916,(460,344));
 (177376,(816,8525));
 (178192,(648,16239));
 (178840,(284,145));
 (179124,(12,3))].
Theorem raised0248 : forallb (test rates floorAt) rows0248 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0248 = true). Qed.
