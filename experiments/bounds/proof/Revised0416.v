From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0416 : list Row3 := [
 (280788,(356,770));
 (281144,(1572,4489));
 (281452,(1264,3561));
 (282716,(336,1019));
 (283052,(3372,14488));
 (286424,(12,14491));
 (286436,(156,801));
 (286592,(536,15380))].
Theorem raised0416 : forallb (test rates floorAt) rows0416 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0416 = true). Qed.
