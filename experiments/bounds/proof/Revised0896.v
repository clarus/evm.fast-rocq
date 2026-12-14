From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0896 : list Row3 := [
 (746672,(448,1711));
 (747120,(448,1687));
 (747568,(416,1402));
 (747984,(2860,245005));
 (750844,(936,1125));
 (751780,(3372,333022));
 (755152,(148,78));
 (755300,(264,402))].
Theorem raised0896 : forallb (test rates floorAt) rows0896 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0896 = true). Qed.
