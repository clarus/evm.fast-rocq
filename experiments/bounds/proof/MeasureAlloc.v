From Galette Require Import Base.
From Candidate Require Import RawStatic StackAllocation.
Open Scope N_scope.
Eval vm_compute in List.map fst (List.filter (fun x => negb (ordinary x)) allocated).
Lemma ordinary_code : forallb ordinary allocated = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
