From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0352 : list Row3 := [
 (251604,(464,697));
 (252068,(580,899));
 (252648,(508,2600));
 (253156,(732,510));
 (253888,(2140,2054));
 (254152,(1876,1958));
 (254980,(1048,1234));
 (256028,(68,11))].
Theorem raised0352 : forallb (test rates floorAt) rows0352 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0352 = true). Qed.
