From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0664 : list Row3 := [
 (431096,(1380,910));
 (432476,(564,784));
 (433040,(456,480));
 (433496,(456,480));
 (433952,(456,480));
 (434408,(456,480));
 (434864,(568,754));
 (435432,(456,480))].
Theorem raised0664 : forallb (test rates floorAt) rows0664 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0664 = true). Qed.
