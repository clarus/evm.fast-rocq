From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0432 : list Row3 := [
 (291256,(728,136327));
 (291984,(640,1126));
 (292624,(752,138029));
 (293376,(684,137770));
 (294060,(68,10));
 (294068,(60,8));
 (294128,(984,265));
 (294920,(192,27))].
Theorem raised0432 : forallb (test rates floorAt) rows0432 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0432 = true). Qed.
