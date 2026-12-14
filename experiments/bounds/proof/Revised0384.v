From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0384 : list Row3 := [
 (267216,(188,1255));
 (267404,(1948,9687));
 (267696,(1656,8143));
 (268528,(824,1434));
 (269352,(668,2917));
 (269624,(396,1378));
 (270020,(1712,12151));
 (270312,(1420,10607))].
Theorem raised0384 : forallb (test rates floorAt) rows0384 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0384 = true). Qed.
