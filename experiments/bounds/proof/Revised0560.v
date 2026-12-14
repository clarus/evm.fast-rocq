From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0560 : list Row3 := [
 (358716,(80,20));
 (358796,(96,20));
 (358892,(572,316));
 (359464,(152,348));
 (359616,(296,352));
 (359912,(420,224));
 (360332,(1296,812));
 (361628,(512,1725))].
Theorem raised0560 : forallb (test rates floorAt) rows0560 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0560 = true). Qed.
