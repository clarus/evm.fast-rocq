From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0728 : list Row3 := [
 (528028,(1112,752));
 (529140,(176,44));
 (529316,(2420,951));
 (529768,(1968,758));
 (531636,(100,20));
 (531736,(132,22));
 (531748,(120,19));
 (531788,(80,16))].
Theorem raised0728 : forallb (test rates floorAt) rows0728 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0728 = true). Qed.
