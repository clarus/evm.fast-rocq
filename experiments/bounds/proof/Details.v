From Galette Require Import Base.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.finite_maps Require Import sptree.
From Galette.cakeml.compiler.backend Require Import labLang lab_to_target lab_filter.
From Galette.cakeml.compiler.backend Require stack_to_lab.
From Galette.cakeml.compiler.backend.semantics Require Import labProps.
From InitE.Compilation Require Import CompilerConfig.
From InitE.Baseline Require Import Artifacts.
From Candidate Require Import StackNames LabSize Padding.
Open Scope N_scope.
From Candidate Require Import Layout.
From InitE.Baseline Require Import Metadata.
Definition details (r:option (list (sec 64) * spt (spt N))) :=
 match r with
 | Some (image,_) => get_shmem_info image 0 [] []
 | None => ([],[]) end.
Lemma measured : details final_layout = (DROP 2 baselineNames,baselineMmio).
Proof. vm_cast_no_check (eq_refl (DROP 2 baselineNames,baselineMmio)). Qed.
