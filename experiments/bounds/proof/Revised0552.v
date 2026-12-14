From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0552 : list Row3 := [
 (357236,(452,280));
 (357688,(148,312));
 (357836,(132,26));
 (357968,(48,10));
 (358016,(84,17));
 (358100,(328,67));
 (358428,(260,60));
 (358688,(28,7))].
Theorem raised0552 : forallb (test rates floorAt) rows0552 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0552 = true). Qed.
