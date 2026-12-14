From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0024 : list Row3 := [
 (6412,(236,39));
 (6452,(196,36));
 (6604,(44,7));
 (6648,(288,38));
 (6668,(268,34));
 (6740,(196,31));
 (6776,(160,28));
 (6896,(40,6))].
Theorem raised0024 : forallb (test rates floorAt) rows0024 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0024 = true). Qed.
