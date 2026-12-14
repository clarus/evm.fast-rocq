(** Finite clock refinement of Galette word_to_stackProof. See wordstack.py. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.num.extra_theories Require Import bit.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.rich_list Require Import lastn.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words byte.
From Galette.HOL.src.n_bit.words Require Import lemmas fcp_defs.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist sptree.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.misc.misc Require Import fromList2.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend.reg_alloc Require Import reg_alloc parmove.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.
From Galette.cakeml.compiler.backend Require Import backend_common stackLang.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend Require Import word_to_stack.
From Galette.cakeml.compiler.backend.semantics Require Import wordConvs.
From Galette.cakeml.compiler.backend.semantics Require wordSem.
From Galette.cakeml.compiler.backend.semantics.wordProps Require stack_swap stack_max clock dec_clock.
From Galette.cakeml.compiler.backend.semantics Require Import stackSem stackProps.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require Import basic compile_props state_rel gc stack_rel moves inst comp_lemmas syntax.

From Galette.cakeml.compiler.backend.semantics.wordProps Require consts.
From Galette.cakeml.semantics.proofs Require Import semanticsProps.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.HOL.src.coalgebras Require Import llist.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.

From Candidate Require Import SlimPrice SlimStartup.

From Candidate Require Import BankWord WordSpace.
From Galette.cakeml.pancake.proofs Require loop_to_wordProof crep_to_loopProof.
From InitE.InitE Require Import Observations.
Section Transfer.
Context {c F : Type}.
Implicit Types (s : wordSem.state 64 (N * c) F) (t : stackSem.state 64 c F).
Definition finish_stack (r : option (stackSem.result 64)) o :=
 (r = Some (Result (Loc 1 0)) /\ o = Success) \/
 (exists f, r = Some (FinalFFI f) /\ o = FFI_outcome f).
Theorem stack_transfer ac k s t lens m j o e :
  word_run s j o e -> coveredOutcome o ->
  state_rel ac k 0 0 s t lens 0 ->
  WordSpace.room s ->
  code.no_install_code (wordSem.code s) -> allowance m (wordSem.code s) ->
  exists n r u, n <= (m+2)*j /\
   evaluate (Call NONE (inl 64) NONE,set_clock n t) = (r,u) /\
   finish_stack r o /\ io_events (ffi u) = e.
Proof.
 intros (res&v&E&R&V) Cov S Safe NI A.
 assert (Good : res <> Some wordSem.Error) by (intros ->;discriminate).
 pose proof (state_rel_with_clock _ _ _ _ _ _ j S) as Sj.
 destruct (comp_Call ac 64 _ k _ _ _ lens (conj E (conj Good Sj))) as
   (ck&Pay&u&r&B&N1&N2&H).
 assert (K : wordSem.code v = wordSem.code s).
 { symmetry. refine (code.no_install_evaluate_const_code _ _ _ _ (conj E (conj _ NI))).
     unfold no_install;cbn [not_created_subprogs];repeat split;discriminate. }
 specialize (Pay m (N.le_0_l _) ltac:(rewrite K;exact A)).
 assert (Free : escaping res = 0).
 { destruct res as [[]|];try reflexivity;discriminate. }
 rewrite Free in Pay. cbn [wordSem.clock wordSem.set_clock bill levy fee] in Pay.
 change (fee 64) with 0 in Pay. exists (j+ck),r,u. split;[nia|]. split;[exact B|].
 destruct (bool_decide (OPTION_MAP compile_result res = r)) eqn:Dec.
 - apply bool_decide_spec in Dec. subst r. destruct H as [F1 _].
   split; [|rewrite <- F1;exact V].
   destruct res as [[x ys|x y|bn|cn| | | | ]|]; cbn [loop_to_wordProof.word_res_map] in R;try discriminate.
   + destruct (bool_decide (x = Loc 1 0)) eqn:X;[|discriminate].
     apply bool_decide_spec in X. subst x. injection R as <-. left. auto.
   + injection R as <-. contradiction.
   + injection R as <-. right. eexists. split; reflexivity.
 - destruct H as (_&_&Big). destruct (Safe _ _ _ E Good) as [sz [Z M]].
   rewrite Z in Big. cbn [the] in Big. lia.
Qed.
End Transfer.
