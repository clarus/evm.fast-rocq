From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0272 : list Row3 := [
 (192852,(1020,17407));
 (193872,(268,15802));
 (194140,(4704,101639));
 (196436,(2408,66662));
 (197288,(1556,50106));
 (198844,(1160,25864));
 (200004,(892,25615));
 (200896,(896,33996))].
Theorem raised0272 : forallb (test rates floorAt) rows0272 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0272 = true). Qed.
