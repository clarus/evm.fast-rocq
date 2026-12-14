From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0088 : list Row3 := [
 (18520,(72,18));
 (18592,(64,11));
 (18596,(60,10));
 (18656,(2608,346));
 (18724,(2540,76));
 (19324,(1940,231));
 (19524,(1740,205));
 (19760,(1504,172))].
Theorem raised0088 : forallb (test rates floorAt) rows0088 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0088 = true). Qed.
