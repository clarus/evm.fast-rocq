From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0744 : list Row3 := [
 (532884,(1976,240));
 (533084,(1776,214));
 (533316,(1544,182));
 (533880,(980,74));
 (534052,(808,61));
 (534356,(504,37));
 (534704,(156,27));
 (534744,(116,24))].
Theorem raised0744 : forallb (test rates floorAt) rows0744 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0744 = true). Qed.
