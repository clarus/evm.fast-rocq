From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0984 : list Row3 := [
 (892712,(932,1694373));
 (893644,(688,16919575));
 (894332,(512,633180));
 (894844,(512,1917573));
 (895356,(512,25903010));
 (895868,(328,65));
 (896196,(356,166));
 (896552,(588,10049))].
Theorem raised0984 : forallb (test rates floorAt) rows0984 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0984 = true). Qed.
