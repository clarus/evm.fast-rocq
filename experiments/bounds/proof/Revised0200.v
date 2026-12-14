From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0200 : list Row3 := [
 (108132,(520,172));
 (108652,(256,86));
 (108908,(284,99));
 (109192,(5460,1390));
 (114652,(3752,1064));
 (118404,(1044,2676));
 (118496,(952,2655));
 (119448,(40,2686))].
Theorem raised0200 : forallb (test rates floorAt) rows0200 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0200 = true). Qed.
