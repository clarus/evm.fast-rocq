From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0256 : list Row3 := [
 (179136,(40,10));
 (179176,(560,159));
 (179736,(2676,2329));
 (182412,(256,2655));
 (182668,(660,98));
 (182716,(612,91));
 (183328,(1316,424));
 (184124,(520,95))].
Theorem raised0256 : forallb (test rates floorAt) rows0256 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0256 = true). Qed.
