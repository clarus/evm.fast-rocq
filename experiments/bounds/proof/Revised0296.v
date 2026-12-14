From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0296 : list Row3 := [
 (218012,(496,6801));
 (218508,(1068,39982));
 (218832,(744,39590));
 (219288,(288,120));
 (219576,(2828,4649));
 (220600,(1804,3752));
 (222404,(160,4683));
 (222564,(1308,6438))].
Theorem raised0296 : forallb (test rates floorAt) rows0296 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0296 = true). Qed.
