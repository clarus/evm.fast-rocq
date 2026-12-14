From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows1032 : list Row3 := [
 (934944,(676,439));
 (935620,(3960,29759));
 (938456,(1124,15835));
 (939580,(28,5));
 (939608,(28,5));
 (939636,(220,1844));
 (939856,(1076,47952));
 (939924,(1008,47937))].
Theorem raised1032 : forallb (test rates floorAt) rows1032 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows1032 = true). Qed.
