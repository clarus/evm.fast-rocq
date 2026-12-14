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

Section Done.
Context {a : N} {F : Type}.
Definition terminal (r : option (result a)) (o : outcome) :=
 match r with Some (FinalFFI f) => o = FFI_outcome f
            | Some (panSem.Return _) => o = Success | _ => False end.
Definition done_at (s : state a F) start k o ev :=
 let run := evaluate (TailCall start [],set_clock k s) in
 terminal (fst run) o /\ io_events (ffi (snd run)) = ev.
Definition launched (s : state a F) start ds k o ev :=
 match decs_stcnames [] ds with
 | None => False
 | Some ctxt =>
   match evaluate_decls (set_structs ctxt s) ds with
   | None => False | Some u => done_at u start k o ev end
 end.
Lemma no_error (r : option (result a)) o : terminal r o -> r <> Some Error.
Proof. intros H ->; contradiction. Qed.
End Done.
