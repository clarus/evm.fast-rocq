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
Local Opaque final_layout nativeCode.
Theorem guest_layout :
 exists xs labs, final_layout = Some (xs,labs) /\
   narrow xs /\ no_install xs /\ prog_to_bytes xs = nativeCode.
Proof. exact (extract final_layout output_checked). Qed.
