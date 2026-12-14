From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.rich_list Require Import lastn.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist sptree.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.misc.misc Require Import fromList2.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require stackLang.
Import stackLang(store_name(..)).
From Galette.cakeml.compiler.backend Require Import backend_common wordLang.
From Galette.cakeml.compiler.backend.semantics Require Import wordSem wordConvs.
From Galette.cakeml.compiler.backend.semantics.wordProps Require consts clock code.
From Galette.cakeml.pancake Require loopLang panLang.
From Galette.cakeml.pancake Require Import loop_to_word.
From Galette.cakeml.pancake.semantics Require loopSem loopProps.
From Galette.cakeml.pancake.proofs Require crep_to_loopProof.
Open Scope N_scope.
From Galette.cakeml.pancake.proofs Require Import loop_to_wordProof.
Open Scope N_scope.
From InitE.Compilation Require Import FrontendCrep FrontendLoops FrontendWords.
From Galette.cakeml.pancake.semantics Require crepSem.
From Candidate Require Import BankConcrete LoopWord.

Lemma actual_locals : forallb (fun d => ALL_DISTINCT (fst (snd d))) loops = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma real_code : code_rel (fromAList loops) (fromAList FrontendWords.words).
Proof.
 intros n args p H. split.
 - rewrite <- words_eq. apply lookup_prog_some_lookup_compile_prog,H.
 - rewrite lookup_fromAList in H. apply ALOOKUP_In in H.
   exact (proj1 (forallb_forall _ _) actual_locals _ H).
Qed.
Local Opaque crep loops FrontendWords.words.
Section Chain.
Context {c F : Type}.
Definition word_ready (l : loopSem.state 64 F) (w : state 64 c F) :=
 (exists len,
    memory w = loopSem.memory l /\
    mdomain w = loopSem.mdomain l /\
    sh_mdomain w = loopSem.sh_mdomain l /\
    clock w = loopSem.clock l /\
    be w = loopSem.be l /\
    ffi w = loopSem.ffi l /\
    ALOOKUP (fmap_to_alist (store w)) CurrHeap = SOME (Word (loopSem.base_addr l)) /\
    ALOOKUP (fmap_to_alist (store w)) HeapLength = SOME (Word len) /\
    loopSem.top_addr l = (loopSem.base_addr l + n2w 2 * len)%w /\
    globals_rel (loopSem.globals l) (store w)) /\
 isEmpty (loopSem.locals l) /\ lookup 0 (locals w) = Some (Loc 1 0) /\
 code w = fromAList FrontendWords.words.
Lemma prepare l w : loopSem.code l = fromAList loops -> word_ready l w -> pending l w.
Proof.
 intros L ((len&A&B&C&D&E&G&H&I&J&K)&M&N&W).
 split;[|auto]. exists len. repeat (split;[assumption|]). rewrite W,L;exact real_code.
Qed.
Definition crep_ready (s : crepSem.state 64 F) l :=
 crep_to_loopProof.state_rel s l /\
 crep_to_loopProof.mem_rel (crepSem.memory s) (loopSem.memory l) (crepSem.memaddrs s) /\
 crep_to_loopProof.globals_rel (crepSem.globals s) (loopSem.globals l) /\
 crepSem.locals s = FEMPTY /\ crepSem.code s = alist_to_fmap crep /\
 loopSem.code l = fromAList loops.
Definition crep_final (res : option (crepSem.result 64)) o :=
 (exists v, res = Some (crepSem.Return v) /\ o = Success) \/
 (exists f, res = Some (crepSem.FinalFFI f) /\ o = FFI_outcome f).
Definition word_run (w : state 64 c F) k o ev :=
 exists r t, evaluate (wordLang.Call None (Some 64) [0] None,set_clock k w) = (r,t) /\
  word_res_map r = crep_to_loopProof.CompleteResult o /\ io_events (ffi t) = ev.
Theorem through_word s u res l w o :
 crepSem.evaluate (crepLang.Call None main [],s) = (res,u) ->
 crep_final res o -> crep_ready s l -> word_ready l w ->
 exists k, k + 36 * crepSem.clock u <= 37 * crepSem.clock s /\
 word_run w k o (io_events (crepSem.ffi u)).
Proof.
 intros E H (S&M&G&L&B&C) W.
 assert (N : res <> Some crepSem.Error) by (destruct H as [(x&->&_)|(x&->&_)];discriminate).
 destruct (improved_crep_to_loop _ _ _ _ E N S M G L B C) as (k&v&Q&T&U).
 assert (A : completed (crep_to_loopProof.nc_res res) o).
 { destruct H as [(x&->&->)|(x&->&->)]; [left|right]; eexists;split;reflexivity. }
 destruct (loop_word _ _ _ _ _ _ _ (prepare _ _ C W) T A) as (r&t&D&F0&P).
 exists k. split;[exact Q|]. exists r,t. split;[exact D|]. split;[exact F0|].
 destruct U as (_&_&_&_&J&_). rewrite P,J. reflexivity.
Qed.
End Chain.
