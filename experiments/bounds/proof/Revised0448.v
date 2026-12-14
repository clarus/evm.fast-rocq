From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0448 : list Row3 := [
 (300892,(316,163));
 (301208,(280,221));
 (301488,(180,260));
 (301668,(284,270));
 (301952,(168,2365));
 (302120,(676,1169));
 (302796,(424,9464));
 (303220,(176,9499))].
Theorem raised0448 : forallb (test rates floorAt) rows0448 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0448 = true). Qed.
