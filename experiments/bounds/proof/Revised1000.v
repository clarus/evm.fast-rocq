From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows1000 : list Row3 := [
 (906272,(2548,25903063));
 (908820,(664,1065));
 (909260,(224,37));
 (909484,(764,2307));
 (909660,(588,2232));
 (909892,(356,1120));
 (910248,(452,268));
 (910700,(92,19))].
Theorem raised1000 : forallb (test rates floorAt) rows1000 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows1000 = true). Qed.
