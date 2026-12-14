From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0544 : list Row3 := [
 (354928,(840,5749));
 (355768,(1084,367));
 (355824,(1028,355));
 (356064,(788,283));
 (356852,(36,7));
 (356888,(24,4));
 (356912,(180,41));
 (357092,(144,71))].
Theorem raised0544 : forallb (test rates floorAt) rows0544 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0544 = true). Qed.
