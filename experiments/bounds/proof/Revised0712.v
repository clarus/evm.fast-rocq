From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0712 : list Row3 := [
 (496628,(696,152));
 (497324,(7156,26080759));
 (504480,(6812,26063408));
 (511292,(5180,26045764));
 (516472,(5140,26045759));
 (521612,(1100,52473800));
 (522712,(1320,964));
 (524032,(264,31))].
Theorem raised0712 : forallb (test rates floorAt) rows0712 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0712 = true). Qed.
