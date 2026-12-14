From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0856 : list Row3 := [
 (704604,(18120,8381));
 (722724,(28,8388));
 (722752,(148,8418));
 (722900,(28,8388));
 (722928,(68,17));
 (722996,(380,146));
 (723376,(4648,768));
 (723904,(4120,644))].
Theorem raised0856 : forallb (test rates floorAt) rows0856 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0856 = true). Qed.
