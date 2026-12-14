From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import sptree alist.
From Galette.cakeml.compiler.backend Require stackLang.
From Candidate Require Import ExactStackPrice StackNames.
Open Scope N_scope.
Definition totals (xs:list (N * stackLang.prog 64)) := List.map (fun x => (fst x,units (snd x))) xs.
Definition prices := Eval vm_compute in totals renamed.
Definition peak := Eval vm_compute in List.fold_left N.max (List.map snd prices) 0.
Lemma totals_exact : totals renamed = prices.
Proof. vm_cast_no_check (eq_refl prices). Qed.
Lemma maximum : forallb (fun x => units (snd x) <=? peak) renamed = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem fits_renamed : Fits peak (fromAList renamed).
Proof.
 intros k p E. rewrite lookup_fromAList in E. apply ALOOKUP_In in E.
 apply N.leb_le. exact (proj1 (forallb_forall _ _) maximum _ E).
Qed.
Set Printing Width 1000.
Set Printing Depth 1000000.
Eval vm_compute in peak.
Eval vm_compute in prices.
