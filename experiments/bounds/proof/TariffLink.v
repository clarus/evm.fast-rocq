From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.HOL.src.finite_maps Require sptree.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.HOL.src.floating_point Require Import binary_ieee machine_ieee.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.semantics Require fpSem ast.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require Import backend_common stackLang.
From Galette.cakeml.compiler.backend Require wordLang stack_names.
From Galette.cakeml.compiler.backend.semantics Require wordSem.
From Galette.cakeml.compiler.backend.semantics Require Import stackSem backendProps stackProps.
Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, gc_fun_type, mem_load_byte_aux,
  mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Import stack_names (find_name, ri_find_name, inst_find_name, dest_find_name, prog_comp, names_ok).
Open Scope N_scope.

From Galette.cakeml.compiler.backend Require stack_remove.
From Galette.cakeml.compiler.backend.proofs Require Import stack_namesProof.
From Candidate Require Import RemovedAll.
From Candidate Require RemovedBase RawBar.


From Galette.cakeml.compiler.backend Require stack_rawcall stack_alloc lab_to_target.
From Galette.HOL.src.finite_maps Require Import sptree.
From Candidate Require Import TariffFront TariffStackPrice WLink.
From Candidate Require Named RawBounds WReal.

Definition halt_program (rg:N) : prog 64 :=
 Seq (Inst (asm.Const rg (n2w 0))) (stackLang.Halt rg).
Lemma exit_verified m (z : Stack) rg : lookup 1 (code z) = Some (halt_program rg) ->
 exit_code m 1 z.
Proof.
 intros D s (S&H&F). pose proof (proj1 (subspt_lookup _ _) S 1 _ D) as Hit.

 exists (empty_env (set_var rg (Word (n2w 0)) (dec_clock s))).
 unfold entry_call, TariffFront.Stack in *. rewrite (ev_call_eq _ _ _ s). cbn [find_code]. rewrite Hit.
 rewrite (proj2 (bool_decide_spec (@NONE (prog 64 * (N * N)) = NONE)) eq_refl).
 cbn [negb]. rewrite (proj2 (N.eqb_neq _ _) H).
 unfold halt_program.
 rewrite (RemovedBase.ev_seq_none _ _ _ _ (RemovedBase.ev_inst_some _ _ _ (RemovedBase.inst_const _ _ _))).
 rewrite RemovedBase.ev_halt. unfold get_var. rewrite RemovedBase.FLOOKUP_set_var_same.
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|exact F].
Qed.

Definition image m (z : Stack) :=
 Fits m (code z) /\ (forall n, FST (SND (compile_oracle z n)) = []) /\
 exists rg, lookup 1 (code z) = Some (halt_program rg).
Lemma finish m (z:Stack) j r v o :
 image m z -> evaluate (entry_call 0,set_clock j z) = (r,v) ->
 finish_stack r o -> Fits m (code v) /\ stack_out m (set_clock j z) r o.
Proof.
 intros (F&A&rg&D) E H. split.
 - intros n p G. exact (F _ _ (Named.old_code (set_clock j z) _ _ _ A E n p G)).
 - destruct H as [[Y V]|(f&Y&V)].
   + right. right. exists 1. split;[exact Y|]. split;[exact V|]. apply (exit_verified _ _ rg). exact D.
   + right. left. exists f; auto.
Qed.
