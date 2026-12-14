From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0160 : list Row3 := [
 (95628,(392,85));
 (96020,(40,6));
 (96024,(36,5));
 (96060,(48,8));
 (96064,(44,7));
 (96108,(344,82));
 (96452,(172,40));
 (96624,(368,200))].
Theorem raised0160 : forallb (test rates floorAt) rows0160 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0160 = true). Qed.
