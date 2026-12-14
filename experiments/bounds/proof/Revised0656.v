From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0656 : list Row3 := [
 (424876,(368,454));
 (425244,(2112,1838));
 (427356,(1280,21324));
 (428636,(492,17817));
 (429128,(28,7));
 (429156,(468,451));
 (429624,(908,820));
 (430532,(564,5155))].
Theorem raised0656 : forallb (test rates floorAt) rows0656 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0656 = true). Qed.
