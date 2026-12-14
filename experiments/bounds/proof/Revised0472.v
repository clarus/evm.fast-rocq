From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0472 : list Row3 := [
 (311936,(360,150));
 (312296,(284,17260));
 (312580,(304,17262));
 (312884,(168,2951));
 (313052,(908,24210));
 (313960,(904,2837));
 (314184,(680,2618));
 (314864,(260,5843))].
Theorem raised0472 : forallb (test rates floorAt) rows0472 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0472 = true). Qed.
