From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0640 : list Row3 := [
 (412500,(940,4118));
 (413440,(480,759));
 (413920,(932,20842));
 (414852,(484,760));
 (415336,(480,759));
 (415816,(384,426));
 (416200,(1284,1252));
 (417484,(372,455))].
Theorem raised0640 : forallb (test rates floorAt) rows0640 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0640 = true). Qed.
