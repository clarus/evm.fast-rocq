From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0368 : list Row3 := [
 (259616,(456,3999));
 (260072,(428,4106));
 (260500,(956,4436));
 (260768,(688,4171));
 (261456,(3028,8045));
 (263252,(1232,238));
 (263928,(556,85));
 (264484,(1392,1321))].
Theorem raised0368 : forallb (test rates floorAt) rows0368 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0368 = true). Qed.
