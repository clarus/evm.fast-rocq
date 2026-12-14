From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0080 : list Row3 := [
 (12180,(140,35));
 (12320,(244,61));
 (12564,(1588,677));
 (14152,(3828,1796));
 (17980,(248,57));
 (18228,(96,18));
 (18240,(84,15));
 (18324,(196,49))].
Theorem raised0080 : forallb (test rates floorAt) rows0080 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0080 = true). Qed.
