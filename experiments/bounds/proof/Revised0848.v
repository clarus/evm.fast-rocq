From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0848 : list Row3 := [
 (702500,(68,15));
 (702568,(144,9));
 (702712,(160,40));
 (702872,(184,46));
 (703056,(516,197));
 (703572,(480,193));
 (704052,(524,162));
 (704576,(28,204))].
Theorem raised0848 : forallb (test rates floorAt) rows0848 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0848 = true). Qed.
