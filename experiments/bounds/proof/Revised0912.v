From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0912 : list Row3 := [
 (762892,(264,1493029));
 (763156,(3820,16917174));
 (766976,(400,100));
 (767376,(32,17));
 (767408,(148,78));
 (767556,(360,243));
 (767916,(6656,96418));
 (774572,(9928,130570))].
Theorem raised0912 : forallb (test rates floorAt) rows0912 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0912 = true). Qed.
