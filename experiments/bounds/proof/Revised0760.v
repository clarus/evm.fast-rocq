From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0760 : list Row3 := [
 (541908,(7048,1628));
 (547504,(1452,231));
 (547904,(1052,227));
 (548956,(5376,1208));
 (552840,(1492,239));
 (553244,(1088,235));
 (554332,(60,620));
 (554392,(112,28))].
Theorem raised0760 : forallb (test rates floorAt) rows0760 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0760 = true). Qed.
