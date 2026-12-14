From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0440 : list Row3 := [
 (295112,(576,369));
 (295688,(1932,14319));
 (297620,(1280,6917));
 (298900,(784,2915));
 (299684,(812,816));
 (300496,(20,5));
 (300516,(376,2378));
 (300540,(352,2374))].
Theorem raised0440 : forallb (test rates floorAt) rows0440 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0440 = true). Qed.
