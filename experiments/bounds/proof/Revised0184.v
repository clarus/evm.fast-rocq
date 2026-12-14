From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0184 : list Row3 := [
 (100888,(220,933));
 (101108,(1012,844));
 (102120,(1552,2329));
 (103020,(652,2068));
 (103672,(652,227));
 (104324,(264,277));
 (104360,(228,270));
 (104588,(8,2))].
Theorem raised0184 : forallb (test rates floorAt) rows0184 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0184 = true). Qed.
