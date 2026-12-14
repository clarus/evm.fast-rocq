From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0464 : list Row3 := [
 (307508,(936,3455));
 (308444,(308,410));
 (308752,(916,27677));
 (309668,(668,24886));
 (310336,(316,401));
 (310652,(164,17084));
 (310816,(640,12475));
 (311456,(480,30008))].
Theorem raised0464 : forallb (test rates floorAt) rows0464 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0464 = true). Qed.
