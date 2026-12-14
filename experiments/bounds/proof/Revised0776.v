From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0776 : list Row3 := [
 (578596,(1472,77933));
 (580068,(3276,1133));
 (583344,(520,182));
 (583864,(592,190));
 (584456,(320,102));
 (584776,(10084,2549));
 (594860,(100,2574));
 (594960,(20,2554))].
Theorem raised0776 : forallb (test rates floorAt) rows0776 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0776 = true). Qed.
