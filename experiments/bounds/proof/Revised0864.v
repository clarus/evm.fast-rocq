From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0864 : list Row3 := [
 (724424,(3600,532));
 (725092,(2932,520));
 (728024,(304,837));
 (728328,(1056,16965));
 (728556,(828,16910));
 (729384,(148,8419));
 (729532,(420,8493));
 (729952,(984,244))].
Theorem raised0864 : forallb (test rates floorAt) rows0864 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0864 = true). Qed.
