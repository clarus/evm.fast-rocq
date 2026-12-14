From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import sptree alist.
From Galette.cakeml.compiler.backend Require Import stack_rawcall.
From Candidate Require Import MeasureRaw RawLimit.
Open Scope N_scope.
Definition schedule := Eval vm_compute in collect_info code0 LN.
Definition funded (x:N*stackLang.prog 64) := item schedule (fst x) (snd x).
Eval vm_compute in List.map fst (List.filter (fun x => negb (funded x)) code0).
Lemma settled : forallb funded code0 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma charges : forall d p, lookup d (fromAList code0) = Some p -> item schedule d p = true.
Proof.
 intros d p H. rewrite lookup_fromAList in H. apply ALOOKUP_In in H.
 exact (proj1 (forallb_forall _ _) settled _ H).
Qed.
