From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows1040 : list Row3 := [
 (940384,(548,145));
 (940932,(276,260));
 (941208,(1868,52560303));
 (943076,(556,52588376));
 (943632,(5204,30367));
 (946628,(2208,10553));
 (948836,(15000,52892326));
 (952540,(11296,52621505))].
Theorem raised1040 : forallb (test rates floorAt) rows1040 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows1040 = true). Qed.
