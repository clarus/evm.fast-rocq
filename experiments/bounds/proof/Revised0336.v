From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0336 : list Row3 := [
 (241104,(856,172));
 (241960,(212,83));
 (242172,(188,202));
 (242360,(168,6799));
 (242528,(708,1061));
 (243236,(580,1373));
 (243816,(708,836));
 (244524,(748,1094))].
Theorem raised0336 : forallb (test rates floorAt) rows0336 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0336 = true). Qed.
