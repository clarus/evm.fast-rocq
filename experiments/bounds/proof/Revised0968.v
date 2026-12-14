From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0968 : list Row3 := [
 (872412,(2240,605451));
 (872980,(1672,604838));
 (874652,(1272,572326));
 (875924,(2240,1693800));
 (876492,(1672,1693187));
 (878164,(2624,16919161));
 (878840,(1948,16918122));
 (880788,(1060,632894))].
Theorem raised0968 : forallb (test rates floorAt) rows0968 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0968 = true). Qed.
