From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0192 : list Row3 := [
 (104596,(8,2));
 (104604,(100,21));
 (104704,(516,311));
 (104908,(312,105));
 (105220,(1224,1099));
 (106444,(1224,1059));
 (107668,(8,2));
 (107676,(456,197))].
Theorem raised0192 : forallb (test rates floorAt) rows0192 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0192 = true). Qed.
