From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0480 : list Row3 := [
 (315124,(408,9028));
 (315532,(516,29614));
 (316048,(168,2365));
 (316216,(764,3377));
 (316980,(1452,53690));
 (318432,(588,26816));
 (319020,(436,26757));
 (319456,(380,26747))].
Theorem raised0480 : forallb (test rates floorAt) rows0480 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0480 = true). Qed.
