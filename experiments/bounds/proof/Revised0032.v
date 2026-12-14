From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0032 : list Row3 := [
 (6936,(1040,70));
 (7508,(468,50));
 (7620,(356,47));
 (7672,(304,44));
 (7920,(56,8));
 (7976,(60,9));
 (7984,(52,7));
 (8036,(56,14))].
Theorem raised0032 : forallb (test rates floorAt) rows0032 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0032 = true). Qed.
