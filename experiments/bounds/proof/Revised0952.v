From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0952 : list Row3 := [
 (845700,(884,586860));
 (846584,(3224,224116));
 (847032,(2776,223772));
 (848420,(1388,71828));
 (849808,(7340,734487));
 (854084,(3064,71881));
 (857148,(1548,54532));
 (857788,(908,53991))].
Theorem raised0952 : forallb (test rates floorAt) rows0952 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0952 = true). Qed.
