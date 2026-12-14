From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0264 : list Row3 := [
 (184644,(416,183));
 (185060,(2300,1399));
 (187360,(1640,1505));
 (187540,(1460,1466));
 (189000,(488,513));
 (189184,(304,53));
 (189488,(3364,5786));
 (191992,(860,1801))].
Theorem raised0264 : forallb (test rates floorAt) rows0264 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0264 = true). Qed.
