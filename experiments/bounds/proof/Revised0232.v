From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0232 : list Row3 := [
 (151136,(1232,6128));
 (152368,(732,3874));
 (153100,(1788,6911));
 (154888,(4964,74058));
 (159852,(640,1126));
 (160492,(848,75525));
 (161340,(9596,2873));
 (170936,(2400,8054))].
Theorem raised0232 : forallb (test rates floorAt) rows0232 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0232 = true). Qed.
