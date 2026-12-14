From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0768 : list Row3 := [
 (554504,(80,20));
 (554584,(5800,15240));
 (560384,(6320,21988));
 (566704,(2972,60014));
 (567664,(2012,59655));
 (569676,(1260,6998));
 (570936,(1428,5166));
 (572364,(6232,76114))].
Theorem raised0768 : forallb (test rates floorAt) rows0768 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0768 = true). Qed.
