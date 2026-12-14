From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0888 : list Row3 := [
 (741508,(656,16896));
 (742164,(1740,35072));
 (743904,(1628,45016));
 (744660,(872,44395));
 (745532,(460,8518));
 (745992,(148,78));
 (746140,(148,69));
 (746288,(384,277))].
Theorem raised0888 : forallb (test rates floorAt) rows0888 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0888 = true). Qed.
