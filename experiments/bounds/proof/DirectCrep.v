(** Finite clocks through pan_to_crep, adapted from the pinned Galette proofs by early.py. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.pancake Require Import panLang pan_common crepLang pan_to_crep.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.pancake.semantics Require Import pan_commonProps crepSem crepProps.
From Galette.cakeml.pancake.proofs Require crep_to_loopProof crep_inlineProof.
Import crep_to_loopProof(semantics_run_res(..)).
Import panSem(word_lab(..), shape_of, flatten).
Open Scope N_scope.
Local Open Scope fmap_scope.
From Galette.cakeml.pancake.proofs Require Import pan_to_crepProof.
From Candidate Require Import Ending.
From InitE.Compilation Require Import FrontendGlobals FrontendCrep.
From Candidate Require Import ToCrep.
Lemma direct : compile_to_crep globals = crep.
Proof. vm_cast_no_check (eq_refl crep). Qed.
Lemma renamed_unique : ALL_DISTINCT (MAP FST (functions globals)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma renamed_local :
 EVERY (panProps.localised_prog ∘ FST ∘ SND ∘ SND) (functions globals) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma renamed_functions :
 EVERY (fun x => is_function x || is_exn_decl x) globals = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma exc_fit : size_of_eids globals < dimword 64.
Proof. vm_compute; reflexivity. Qed.
