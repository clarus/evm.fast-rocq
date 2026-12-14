From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0496 : list Row3 := [
 (323640,(452,305));
 (324092,(576,2716));
 (324668,(1100,5713));
 (325768,(292,346));
 (325808,(252,338));
 (326060,(796,9118));
 (326856,(264,8098));
 (327120,(384,6135))].
Theorem raised0496 : forallb (test rates floorAt) rows0496 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0496 = true). Qed.
