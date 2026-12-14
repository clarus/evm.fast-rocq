From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0608 : list Row3 := [
 (386132,(920,806));
 (387052,(616,598));
 (387668,(2136,3321));
 (389804,(172,46));
 (389976,(460,151));
 (390436,(924,243));
 (391360,(368,454));
 (391728,(368,454))].
Theorem raised0608 : forallb (test rates floorAt) rows0608 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0608 = true). Qed.
