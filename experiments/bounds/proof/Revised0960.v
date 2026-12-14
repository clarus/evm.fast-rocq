From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0960 : list Row3 := [
 (858696,(2488,396752));
 (861184,(776,1772851));
 (861960,(3524,60529));
 (865484,(648,60659));
 (866132,(628,440));
 (866760,(4236,25769555));
 (870996,(144,9086));
 (871140,(1272,203696))].
Theorem raised0960 : forallb (test rates floorAt) rows0960 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0960 = true). Qed.
