From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0064 : list Row3 := [
 (10704,(36,7));
 (10740,(68,10));
 (10808,(200,50));
 (11008,(52,11));
 (11060,(96,7));
 (11156,(52,20));
 (11208,(96,7));
 (11304,(52,20))].
Theorem raised0064 : forallb (test rates floorAt) rows0064 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0064 = true). Qed.
