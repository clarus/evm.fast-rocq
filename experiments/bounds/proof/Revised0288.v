From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0288 : list Row3 := [
 (208272,(236,1308));
 (208464,(44,7));
 (208508,(276,1602));
 (208784,(216,1258));
 (209000,(188,1255));
 (209188,(4428,38735));
 (213616,(716,730));
 (214332,(3680,5915))].
Theorem raised0288 : forallb (test rates floorAt) rows0288 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0288 = true). Qed.
