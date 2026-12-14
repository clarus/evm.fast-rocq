From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0576 : list Row3 := [
 (365004,(1640,2347));
 (366644,(36,9));
 (366680,(24,6));
 (366704,(56,12));
 (366760,(168,200));
 (366928,(168,2365));
 (367096,(168,233));
 (367264,(156,2397))].
Theorem raised0576 : forallb (test rates floorAt) rows0576 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0576 = true). Qed.
