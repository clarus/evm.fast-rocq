From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0456 : list Row3 := [
 (303396,(484,9369));
 (303880,(1412,21815));
 (305292,(368,352));
 (305660,(292,9630));
 (305952,(572,14453));
 (306524,(264,14768));
 (306788,(456,17052));
 (307244,(264,17367))].
Theorem raised0456 : forallb (test rates floorAt) rows0456 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0456 = true). Qed.
