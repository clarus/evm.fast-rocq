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
Definition bare := MAP stack_to_lab.prog_to_section renamed.
Definition filtered := filter_skip bare.
Definition final_layout := remove_labels 5 ac 0 LN (find_ffi_names filtered) filtered.
Definition project (r : option (list (sec 64) * spt (spt N))) :=
 match r with
 | Some (image,_) => (layoutCheck image,prog_to_bytes image)
 | None => (false,[]) end.
Lemma extract r : project r = (true,nativeCode) ->
 exists xs labs, r = Some (xs,labs) /\
   narrow xs /\ no_install xs /\ prog_to_bytes xs = nativeCode.
Proof.
 destruct r as [[xs labs]|]; [|discriminate].
 unfold project. intro H. injection H as G D.
 destruct (layout_ok _ G) as [N I]. exists xs,labs. auto.
Qed.
Definition output := project final_layout.
Theorem output_checked : output = (true,nativeCode).
Proof. vm_cast_no_check (eq_refl (true,nativeCode)). Qed.
