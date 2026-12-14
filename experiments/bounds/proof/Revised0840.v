From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0840 : list Row3 := [
 (657180,(1084,327501));
 (658264,(5820,1643535));
 (660108,(3976,1639999));
 (664084,(976,213948));
 (665060,(980,328220));
 (666040,(808,1644016));
 (666848,(35608,9056));
 (702456,(44,9))].
Theorem raised0840 : forallb (test rates floorAt) rows0840 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0840 = true). Qed.
