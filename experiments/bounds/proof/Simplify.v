(** Finite clocks through pan_simp, adapted from the pinned Galette proofs by early.py. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.pancake Require Import panLang pan_simp.
From Galette.cakeml.pancake.semantics Require Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
From Galette.cakeml.pancake.proofs Require Import pan_simpProof.
From Candidate Require Import Ending.

Section P.
Context {a : N} {F : Type}.
Theorem simplified_run (s : state a F) start ds k o ev :
 code s = FEMPTY -> launched s start ds k o ev ->
 launched s start (compile_prog ds) k o ev.
Proof.
 intros C. unfold launched. rewrite decs_stcnames_compile_prog.
 destruct (decs_stcnames [] ds) as [ctxt|]; [|auto].
 destruct (evaluate_decls (set_structs ctxt s) ds) as [u|] eqn:E; [|contradiction].
 assert (A : state_rel (set_structs ctxt s) (set_structs ctxt s) (code (set_structs ctxt s))).
 { split;[destruct s;reflexivity|]. cbn [code set_structs]. rewrite C.
   split; [auto|intros f vs p sh H;discriminate]. }
 destruct (state_rel_evaluate_decls_aux _ _ _ _ A E) as [t [G [T [_ X]]]].
 rewrite G. unfold done_at. cbv zeta.
 destruct (evaluate (TailCall start [],set_clock k u)) as [r v] eqn:D.
 intros [R L]. pose proof (compile_correct_aux _ _ _ _ (code t) D (no_error _ _ R) X) as B.
 replace (set_clock k t) with (set_code (code t) (set_clock k u)) by
  (rewrite T; destruct u;reflexivity).
 rewrite B. split;assumption.
Qed.
End P.
