From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows1024 : list Row3 := [
 (923252,(6848,6309));
 (926820,(3280,16549));
 (928516,(1584,14243));
 (930100,(408,272));
 (930508,(3404,4723));
 (931020,(2892,4207));
 (933912,(1708,6545));
 (934352,(1268,522))].
Theorem raised1024 : forallb (test rates floorAt) rows1024 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows1024 = true). Qed.
