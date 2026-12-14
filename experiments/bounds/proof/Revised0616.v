From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0616 : list Row3 := [
 (392096,(248,79));
 (392344,(912,2021));
 (393256,(720,1520));
 (393976,(776,2113));
 (394752,(368,454));
 (395120,(2560,3062));
 (397680,(348,121));
 (398028,(1176,1177))].
Theorem raised0616 : forallb (test rates floorAt) rows0616 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0616 = true). Qed.
