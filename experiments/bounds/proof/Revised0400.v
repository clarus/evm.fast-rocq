From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0400 : list Row3 := [
 (276520,(24,6));
 (276544,(28,5));
 (276572,(8,2));
 (276580,(12,3));
 (276592,(716,730));
 (277308,(208,141));
 (277516,(40,206));
 (277556,(440,169))].
Theorem raised0400 : forallb (test rates floorAt) rows0400 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0400 = true). Qed.
