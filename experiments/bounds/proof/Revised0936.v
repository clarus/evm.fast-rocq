From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0936 : list Row3 := [
 (804640,(1192,63144));
 (805832,(1292,35779));
 (807124,(1056,126145));
 (808180,(660,641616));
 (808840,(5660,235732));
 (814500,(7040,342570));
 (821540,(1348,779540));
 (822888,(2812,2884011))].
Theorem raised0936 : forallb (test rates floorAt) rows0936 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0936 = true). Qed.
