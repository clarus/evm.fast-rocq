From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0016 : list Row3 := [
 (5440,(396,156));
 (5836,(20,5));
 (5856,(28,7));
 (5884,(380,153));
 (6264,(20,5));
 (6284,(28,7));
 (6312,(336,47));
 (6336,(312,42))].
Theorem raised0016 : forallb (test rates floorAt) rows0016 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0016 = true). Qed.
