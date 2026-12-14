From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0240 : list Row3 := [
 (172184,(1152,7559));
 (172212,(1124,7538));
 (172708,(628,7543));
 (173336,(472,7692));
 (173808,(1448,8533));
 (174232,(1024,8110));
 (174720,(536,7525));
 (175256,(272,16282))].
Theorem raised0240 : forallb (test rates floorAt) rows0240 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0240 = true). Qed.
