From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0144 : list Row3 := [
 (87592,(268,56));
 (87816,(44,7));
 (87860,(2372,1218));
 (90232,(320,1285));
 (90552,(1964,241));
 (92516,(616,497));
 (92564,(568,487));
 (93132,(540,591))].
Theorem raised0144 : forallb (test rates floorAt) rows0144 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0144 = true). Qed.
