From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows1048 : list Row3 := [
 (952844,(10992,52621298));
 (952908,(10928,269));
 (955760,(8076,52616626));
 (956220,(7616,52616621));
 (956804,(7032,52615774));
 (961340,(2496,56844));
 (962116,(1720,56393));
 (962412,(1424,56041))].
Theorem raised1048 : forallb (test rates floorAt) rows1048 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows1048 = true). Qed.
