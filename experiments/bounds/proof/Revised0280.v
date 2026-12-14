From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0280 : list Row3 := [
 (201792,(1028,25691));
 (202820,(760,25442));
 (203580,(1796,137075));
 (203920,(1456,136839));
 (205376,(1236,702203));
 (206612,(1028,828620));
 (207640,(360,202));
 (208000,(272,1265))].
Theorem raised0280 : forallb (test rates floorAt) rows0280 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0280 = true). Qed.
