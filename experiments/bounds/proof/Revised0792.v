From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0792 : list Row3 := [
 (599064,(1036,2841));
 (600100,(1920,3313));
 (600368,(1652,3087));
 (600468,(1552,3063));
 (602020,(524,10934));
 (602544,(304,10970));
 (602848,(356,252));
 (602888,(316,244))].
Theorem raised0792 : forallb (test rates floorAt) rows0792 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0792 = true). Qed.
