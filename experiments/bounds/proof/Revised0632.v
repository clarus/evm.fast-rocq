From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0632 : list Row3 := [
 (402300,(172,341));
 (402472,(3504,3023));
 (403876,(2100,1624));
 (405976,(268,385));
 (406244,(268,2550));
 (406512,(1112,31655));
 (407624,(4112,81288));
 (411736,(764,1393))].
Theorem raised0632 : forallb (test rates floorAt) rows0632 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0632 = true). Qed.
