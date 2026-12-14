From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0832 : list Row3 := [
 (637308,(488,6490));
 (637796,(6248,970977));
 (639456,(4588,969188));
 (644044,(2152,992212));
 (646196,(2936,14161));
 (649132,(5136,45981));
 (654268,(1576,12128));
 (655844,(1336,213230))].
Theorem raised0832 : forallb (test rates floorAt) rows0832 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0832 = true). Qed.
