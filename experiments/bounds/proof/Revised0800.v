From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0800 : list Row3 := [
 (603204,(356,260));
 (603244,(316,252));
 (603560,(300,159));
 (603596,(264,152));
 (603860,(324,603));
 (603900,(284,595));
 (604184,(16,13));
 (604200,(20,75))].
Theorem raised0800 : forallb (test rates floorAt) rows0800 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0800 = true). Qed.
