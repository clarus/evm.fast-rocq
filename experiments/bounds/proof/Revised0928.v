From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0928 : list Row3 := [
 (791084,(8,29));
 (791092,(148,78));
 (791240,(432,683));
 (791672,(4784,266594));
 (796456,(5704,374051));
 (802160,(1276,641269));
 (802608,(828,640743));
 (803436,(1204,88801))].
Theorem raised0928 : forallb (test rates floorAt) rows0928 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0928 = true). Qed.
