From Galette Require Import Base.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.finite_maps Require Import sptree alist.
From Galette.cakeml.compiler.backend Require wordLang word_to_stack.
From Candidate Require Import WordChecked SlimReal SlimPrice Daylight Depth Ranked.
From InitE.Compilation Require Import CompilerConfig.
Open Scope N_scope.
Definition frame_peak := Eval vm_compute in
 List.fold_left N.max (List.map snd (toAList (heights optimized))) 0.
Definition shared_peak := Eval vm_compute in
 List.fold_left N.max (List.map (fun x => bill (snd (snd x))) optimized) 0.
Eval vm_compute in (frame_peak,shared_peak).
Theorem checked_table : table_ok optimized frame_peak.
Proof.
 unfold table_ok. split; [vm_cast_no_check (eq_refl (@None (N * wordLang.prog 64)))|].
 split;[vm_cast_no_check (eq_refl (@None (N * wordLang.prog 64)))|].
 split;[vm_cast_no_check (eq_refl true)|].
 split;[vm_cast_no_check (eq_refl true)|].
 split; vm_cast_no_check (eq_refl true).
Qed.
