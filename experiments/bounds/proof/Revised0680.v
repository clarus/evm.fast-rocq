From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0680 : list Row3 := [
 (448084,(724,21464));
 (448808,(496,20945));
 (449304,(4912,207184));
 (450056,(4160,200739));
 (454216,(2208,62646));
 (456424,(12432,26110089));
 (468856,(508,2648));
 (469364,(376,114))].
Theorem raised0680 : forallb (test rates floorAt) rows0680 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0680 = true). Qed.
