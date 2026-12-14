From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0320 : list Row3 := [
 (231824,(608,4024));
 (232000,(432,3181));
 (232432,(184,209));
 (232616,(204,207));
 (232820,(276,222));
 (233096,(256,218));
 (233352,(276,260));
 (233628,(44,11))].
Theorem raised0320 : forallb (test rates floorAt) rows0320 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0320 = true). Qed.
