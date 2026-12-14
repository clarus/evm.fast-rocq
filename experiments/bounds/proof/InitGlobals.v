(** Finite clocks through pan_globals, adapted from the pinned Galette proofs by early.py. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.num.extra_theories Require Import bit.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.pancake Require Import panLang pan_globals.
From Galette.cakeml.pancake.semantics Require Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
From Galette.cakeml.pancake.proofs Require Import pan_globalsProof.
From Candidate Require Import Ending.
Open Scope hol_string_scope.
Section Operational.
Context {a : N} {ffi_t : Type}.
Implicit Types s t : state a ffi_t.

Lemma reset_locals t start k o ev :
 done_at t start k o ev -> done_at (set_locals FEMPTY t) start k o ev.
Proof.
 unfold done_at. cbv zeta.
  rewrite sc_sl. rewrite !evaluate_unfold. cbn [evaluate_body OPT_MMAP]. cbn beta iota.
  rewrite code_sl, clock_sl. destruct (lookup_code _ _ _) as [[p0 [nl rsh]]|]; [|auto].
  destruct (clock (set_clock k t) =? 0); [auto|].
  rewrite sl_dec_clock. destruct (fix_clock _ _) as [r st].
  destruct r as [[| | | |retv|eid exn|ff]|]; try (auto).
Qed.


Lemma renamed s f g start k o ev :
 done_at s start k o ev ->
 done_at (set_code (fperm_code f g (code s)) s) (fperm_name f g start) k o ev.
Proof.
 unfold done_at; cbv zeta.
 change (TailCall (fperm_name f g start) []) with (fperm f g (TailCall start [] : prog a)).
 rewrite evaluate_fperm'. destruct (evaluate (TailCall start [],set_clock k s)). auto.
Qed.
Lemma global_state ctxt s t start k o ev : state_rel true ctxt s t ->
 done_at s start k o ev -> done_at t start k o ev.
Proof.
 intros R. unfold done_at; cbv zeta.
 destruct (evaluate (TailCall start [],set_clock k s)) as [r st] eqn:E.
 intros [X Y].
 destruct (compile_correct (TailCall start []) (set_clock k s) r ctxt (set_clock k t) st
    (conj (sr_set_clock _ _ _ _ k R) (conj E (no_error _ _ X)))) as (t' & Et & Hr').
 cbn [compile MAP List.map] in Et. rewrite Et. split;[exact X|].
 cbn [snd]. rewrite <- (sr_ffi _ _ _ _ Hr'). exact Y.
Qed.
Theorem wrapper_clock : forall (s s' : state a ffi_t) start start' body rshape args' body' j o ev,
  FLOOKUP (code s) start = SOME ([], (Seq body (TailCall start' []), rshape)) /\
  FLOOKUP (code s) start' = SOME (args', (body', rshape)) /\
  (forall k, evaluate (body, set_clock k (set_locals FEMPTY s)) = (NONE, set_clock k s')) /\
  io_events (ffi s') = io_events (ffi s) ->
  done_at s' start' j o ev -> done_at s start (SUC j) o ev.
Proof.
  intros s s' start start' body rshape args' body' j o ev (Hm & Hm' & Hb & Hio).
  assert (Hc : code s' = code s).
  { pose proof (evaluate_invariants _ _ _ _ (Hb 0)) as (_ & _ & _ & _ & _ & _ & Hc & _).
    exact Hc. }
  assert (Hsh : forall k rv, fst (evaluate (TailCall start' [], set_clock k s')) = SOME (Return rv) ->
                  shape_of rv = rshape).
  { intros k rv E. destruct (evaluate (TailCall start' [], set_clock k s')) as [r2 t2] eqn:E2.
    cbn in E. subst r2. destruct (tailcall_facts _ _ _ _ E2) as (_ & _ & _ & HR).
    destruct (HR rv eq_refl) as (vs & b & rsh & EF & Hr). cbn [code set_clock] in EF.
    rewrite Hc, Hm' in EF. injection EF as _ _ <-. exact Hr. }

  unfold done_at. cbv zeta.
  destruct (init_call_step s s' start start' body rshape j Hm (Hsh j) (Hb j)) as [A B].
  rewrite A,B. auto.
Qed.
Theorem init_clock : forall (s s' : state a ffi_t) start start' body rshape args' body' j o ev,
  FLOOKUP (code s) start = SOME ([], (Seq body (TailCall start' []), rshape)) /\
  FLOOKUP (code s) start' = SOME (args', (body', rshape)) /\
  evaluate (body, set_locals FEMPTY s) = (NONE, s') /\
  clock s' = clock s /\
  io_events (ffi s') = io_events (ffi s) ->
  done_at s' start' j o ev -> done_at s start (SUC j) o ev.
Proof.
  intros s s' start start' body rshape args' body' j o ev (Hm & Hm' & Hb & Hck & Hio).
  apply (wrapper_clock s s' start start' body rshape args' body'). split; [exact Hm|split; [exact Hm'|split; [|exact Hio]]].
  intros k.
  assert (H0 : evaluate (body, set_clock (clock (set_locals FEMPTY s) - clock s) (set_locals FEMPTY s)) =
               (NONE, set_clock 0 s')).
  { apply evaluate_clock_sub. split; [|discriminate]. rewrite Hb. f_equal.
    rewrite set_clock_set_clock. cbn [clock set_clock]. rewrite N.add_0_l, <- Hck. symmetry; apply set_clock_id. }
  rewrite clock_sl, N.sub_diag in H0.
  assert (Hnt : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
  pose proof (evaluate_add_clock_eq body (set_clock 0 (set_locals FEMPTY s)) NONE (set_clock 0 s') k
                (conj H0 Hnt)) as HA.
  rewrite !clock_set_clock_, N.add_0_l, !set_clock_set_clock in HA. exact HA.
Qed.

End Operational.
