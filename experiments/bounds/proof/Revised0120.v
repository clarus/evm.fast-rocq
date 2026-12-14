From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0120 : list Row3 := [
 (29520,(652,249));
 (30172,(220,55));
 (30392,(756,281));
 (31020,(128,23));
 (31148,(1144,465));
 (32292,(504,208));
 (32488,(308,67));
 (32796,(296,391))].
Theorem raised0120 : forallb (test rates floorAt) rows0120 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0120 = true). Qed.
