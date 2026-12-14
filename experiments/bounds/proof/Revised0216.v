From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0216 : list Row3 := [
 (123944,(60,2041));
 (124004,(60,190));
 (124064,(1060,4308));
 (124156,(968,4287));
 (125124,(60,4323));
 (125184,(60,620));
 (125244,(112,28));
 (125356,(80,20))].
Theorem raised0216 : forallb (test rates floorAt) rows0216 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0216 = true). Qed.
