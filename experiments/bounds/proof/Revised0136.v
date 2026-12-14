From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0136 : list Row3 := [
 (84200,(1872,378));
 (84432,(1640,322));
 (86072,(372,415));
 (86108,(336,408));
 (86276,(168,407));
 (86444,(1136,768));
 (86644,(936,688));
 (87580,(12,3))].
Theorem raised0136 : forallb (test rates floorAt) rows0136 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0136 = true). Qed.
