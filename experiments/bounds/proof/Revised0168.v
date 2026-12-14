From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0168 : list Row3 := [
 (96992,(364,83));
 (97356,(12,85));
 (97368,(224,84));
 (97592,(4,41));
 (97596,(172,40));
 (97768,(720,808));
 (98488,(720,768));
 (99208,(144,24))].
Theorem raised0168 : forallb (test rates floorAt) rows0168 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0168 = true). Qed.
