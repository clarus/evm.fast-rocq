From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0224 : list Row3 := [
 (125436,(24,13));
 (125460,(4120,11517));
 (129580,(6220,17381));
 (135800,(7700,23471));
 (143500,(1400,29298));
 (143972,(928,29109));
 (144900,(6236,53726));
 (147220,(3916,29410))].
Theorem raised0224 : forallb (test rates floorAt) rows0224 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0224 = true). Qed.
