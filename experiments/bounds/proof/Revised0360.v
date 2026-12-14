From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0360 : list Row3 := [
 (256096,(1712,2906));
 (256488,(1320,2152));
 (256604,(1204,2106));
 (257808,(328,2974));
 (258136,(28,90));
 (258164,(240,47));
 (258404,(452,1027));
 (258856,(760,1174))].
Theorem raised0360 : forallb (test rates floorAt) rows0360 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0360 = true). Qed.
