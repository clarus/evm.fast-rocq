From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0992 : list Row3 := [
 (897140,(2332,77498));
 (899472,(716,1770));
 (900188,(2104,1881));
 (901004,(1288,1200));
 (901176,(1116,1194));
 (901772,(520,140));
 (902292,(476,172));
 (902768,(3504,7097))].
Theorem raised0992 : forallb (test rates floorAt) rows0992 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0992 = true). Qed.
