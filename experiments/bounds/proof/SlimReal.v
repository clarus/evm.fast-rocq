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


From Candidate Require Import BankWord GuestWord AllocBound SlimPrice SlimStartup SlimLink Daylight WordSpace Depth Ranked.
From Candidate Require WordSimulation.
From InitE.InitE Require Import SourceSemantics Observations.
From InitE.Guest Require Import HostMemory GasLimit.
From InitE.Compilation Require Import FrontendWords CompilerConfig.
From Candidate Require Import Tight.
From Galette.cakeml.compiler.backend.proofs Require word_simpProof.
From Galette.cakeml.compiler.backend Require backend word_to_word.
Definition charged (x:N*(N*wordLang.prog 64)) :=
 (bill (snd (snd x)) <=? 2 + fee (fst x)) && (depth (snd (snd x)) <=? 2).
Definition heights (ps : list (N * (N * wordLang.prog 64))) :=
 mapi (fun n '(arg_count, prog) => FST (SND (compile_prog ac false prog arg_count regs (Nil, 0)))) (fromAList ps).
Definition table_ok (ps : list (N * (N * wordLang.prog 64))) lim :=
 ALOOKUP ps wordLang.raise_stub_location = NONE /\
 ALOOKUP ps wordLang.store_consts_stub_location = NONE /\
 EVERY (fun '(n, (m, prog)) => flat_exp_conventions prog &&
     post_alloc_conventions regs prog) ps /\
 all_static ps = true /\ (forallb charged ps = true) /\
 ranked levels (fromAList ps) (heights ps) lim = true.
Section FirstStack.
Context {c : Type}.
Implicit Types t : stackSem.state 64 c HostMemory.
Definition make_word t ps oracle := make_init ac regs t (fromAList ps) oracle.
Definition ready_stack i t ps oracle lim :=
 code t = fromAList (SND (SND (SND (word_to_stack.compile ac false ps)))) /\
 init_state_ok ac regs t oracle /\
 is_true (isPREFIX (FST (word_to_stack.compile ac false ps)) (bitmaps t)) /\
 valid_initial i (wordSem.set_code (fromAList FrontendWords.words) (make_word t ps oracle)) /\
 word_simpProof.gc_fun_const_ok (gc_fun t) /\
 1 + 40*(lim + 3) <= LENGTH (stackSem.stack t).
Theorem first_stack i s k o e ps lim t oracle :
 sourceBehaviour i = Terminate o e -> coveredOutcome o ->
 ready i s -> Minimal s entryName k o e ->
 word_to_word.compile (backend.word_to_word_conf checkpointBackendConfig) ac FrontendWords.words = ([], ps) ->
 table_ok ps lim -> ready_stack i t ps oracle lim ->
 exists n r u, n <= 4*(37*(k+1)) /\
    evaluate (Call NONE (inl 64) NONE,set_clock n t) = (r,u) /\
    finish_stack r o /\ io_events (ffi u) = e.
Proof.
 intros T C R M P (D&E&U&B&H&DepthOK) (K&I&Q&V&G&L).
 pose proof (setup_compiler ac ps t regs oracle
     (conj K (conj eq_refl (conj I (conj D (conj E (conj Q U))))))) as Rel.
 destruct (optimized_word _ _ _ _ _ _ _ _ T R M V G eq_refl P) as (j&J&Run).
 change (word_run (make_word t ps oracle) j o e) in Run.
 assert (A : allowance 2 (fromAList ps)).
 { intros f a p F. rewrite lookup_fromAList in F. apply ALOOKUP_In in F.
   pose proof (proj1 (forallb_forall _ _) H _ F) as M0.
   unfold charged in M0. rewrite Bool.andb_true_iff,!N.leb_le in M0; exact M0. }
 assert (Mem : room (make_word t ps oracle)).
 { apply (sufficient _ levels lim);[reflexivity|reflexivity|exact DepthOK|rewrite main_level;lia|].
   unfold Rank.space. rewrite main_level. exact L. }
 destruct (stack_transfer ac regs _ t [] 2 j o e Run C Rel Mem
   (proj1 (proj2 (static_props _ B))) A) as (n&r&v&Y&Z).
 exists n,r,v. split;[lia|exact Z].
Qed.
End FirstStack.
