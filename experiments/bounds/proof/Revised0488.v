From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0488 : list Row3 := [
 (319836,(1100,30977));
 (320936,(404,2424));
 (320976,(364,2416));
 (321340,(1536,18195));
 (322040,(836,5917));
 (322876,(84,15));
 (322960,(340,398));
 (323300,(340,378))].
Theorem raised0488 : forallb (test rates floorAt) rows0488 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0488 = true). Qed.
