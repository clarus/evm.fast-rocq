From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0128 : list Row3 := [
 (33092,(180,45));
 (33272,(18328,4580));
 (51600,(244,57));
 (51632,(212,51));
 (51844,(1276,9669));
 (52020,(1100,9587));
 (53120,(29904,7474));
 (83024,(1176,771))].
Theorem raised0128 : forallb (test rates floorAt) rows0128 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0128 = true). Qed.
