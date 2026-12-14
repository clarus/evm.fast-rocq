From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0872 : list Row3 := [
 (730936,(892,704));
 (731828,(836,8856));
 (732664,(504,9236));
 (733168,(148,78));
 (733316,(148,69));
 (733464,(228,57));
 (733692,(116,27));
 (733808,(292,92))].
Theorem raised0872 : forallb (test rates floorAt) rows0872 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0872 = true). Qed.
