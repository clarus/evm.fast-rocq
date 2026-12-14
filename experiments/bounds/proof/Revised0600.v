From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0600 : list Row3 := [
 (380224,(612,536));
 (380836,(668,523));
 (381504,(668,523));
 (382172,(668,523));
 (382840,(516,472));
 (383356,(936,670));
 (384292,(920,633));
 (385212,(920,633))].
Theorem raised0600 : forallb (test rates floorAt) rows0600 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0600 = true). Qed.
