From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0208 : list Row3 := [
 (119488,(3496,605));
 (119840,(3144,531));
 (120176,(2808,462));
 (120712,(2272,448));
 (122984,(280,80));
 (123264,(596,179));
 (123860,(40,615));
 (123900,(44,2687))].
Theorem raised0208 : forallb (test rates floorAt) rows0208 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0208 = true). Qed.
