From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0072 : list Row3 := [
 (11356,(400,94));
 (11756,(20,5));
 (11776,(20,5));
 (11796,(20,5));
 (11816,(20,5));
 (11836,(112,28));
 (11948,(108,27));
 (12056,(124,31))].
Theorem raised0072 : forallb (test rates floorAt) rows0072 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0072 = true). Qed.
