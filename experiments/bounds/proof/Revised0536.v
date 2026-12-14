From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0536 : list Row3 := [
 (348724,(4072,1532));
 (350452,(2344,711));
 (352796,(2972,8187));
 (352848,(2920,8176));
 (353172,(2596,7005));
 (353860,(1908,5948));
 (354124,(1644,97));
 (354672,(1096,11))].
Theorem raised0536 : forallb (test rates floorAt) rows0536 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0536 = true). Qed.
