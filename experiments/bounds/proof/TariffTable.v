From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import sptree alist.
From Galette.cakeml.compiler.backend Require stackLang.
From Candidate Require Import TariffStackPrice StackNames.
Open Scope N_scope.
Definition test (x:N*stackLang.prog 64) :=
 (units (snd x) <=? 3807 + premium (fst x)) && (depth (snd x) <=? 3807).
Lemma funded : forallb test renamed = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem fits_renamed : Fits 3807 (fromAList renamed).
Proof.
 intros k p E. rewrite lookup_fromAList in E. apply ALOOKUP_In in E.
 pose proof (proj1 (forallb_forall _ _) funded _ E) as B.
 unfold test in B;apply Bool.andb_true_iff in B as [L D].
 split;apply N.leb_le;assumption.
Qed.
Definition info (x:N*stackLang.prog 64) := (fst x,(units (snd x),(depth (snd x),premium (fst x)))).
Definition measures := Eval vm_compute in (List.map info renamed).
Lemma actual : List.map info renamed=measures.
Proof. vm_cast_no_check (eq_refl measures). Qed.
Set Printing Width 100000.
Set Printing Depth 1000000.
Eval vm_compute in measures.
