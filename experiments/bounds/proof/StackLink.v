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
From Candidate Require Import ExactFront ExactStackPrice WLink.
From Candidate Require Named RawBounds WReal.

Definition halt_program (rg:N) : prog 64 :=
 Seq (Inst (asm.Const rg (n2w 0))) (stackLang.Halt rg).
Lemma exit_verified m (z : Stack) rg : lookup 1 (code z) = Some (halt_program rg) ->
 exit_code m 1 z.
Proof.
 intros D s (S&H&F). pose proof (proj1 (subspt_lookup _ _) S 1 _ D) as Hit.

 exists (empty_env (set_var rg (Word (n2w 0)) (dec_clock s))).
 unfold entry_call, ExactFront.Stack in *. rewrite (ev_call_eq _ _ _ s). cbn [find_code]. rewrite Hit.
 rewrite (proj2 (bool_decide_spec (@NONE (prog 64 * (N * N)) = NONE)) eq_refl).
 cbn [negb]. rewrite (proj2 (N.eqb_neq _ _) H).
 unfold halt_program.
 rewrite (RemovedBase.ev_seq_none _ _ _ _ (RemovedBase.ev_inst_some _ _ _ (RemovedBase.inst_const _ _ _))).
 rewrite RemovedBase.ev_halt. unfold get_var. rewrite RemovedBase.FLOOKUP_set_var_same.
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|exact F].
Qed.

Definition raw_state (xs:list (N * prog 64)) (s:Stack) :=
 set_code (fromAList (stack_rawcall.compile xs)) s.
Definition raw_conditions xs (s:Stack) :=
 ALL_DISTINCT (MAP FST xs) /\ use_stack s /\ code s = fromAList xs.
Definition remove_conditions (a z:Stack) :=
 exists gen limit k off t,
   RemovedAll.Clean a /\ RemovedBase.state_rel false off k a t /\
   lookup 0 (code z) = Some (Seq (stack_remove.init_code gen limit k) (Call None (inl 64) None)) /\
   evaluate (stack_remove.init_code gen limit k,set_clock 0 z) = (None,t).
Definition pipeline (s z:Stack) :=
 exists xs rest gc d init f rename,
  let r := raw_state xs s in
  let a := RawBar.tr rest gc d (regs r) r in
  raw_conditions xs s /\ RawBar.CI rest d r /\ remove_conditions a init /\
  Named.can_rename f rename init /\ z = rename_state rename f init.
Theorem transfer (s z:Stack) n r u :
 pipeline s z -> evaluate (entry_call 64,set_clock n s) = (r,u) -> r <> Some Error ->
 exists j v, j <= 2*n+1 /\
  evaluate (entry_call 0,set_clock j z) = (r,v) /\ ffi v = ffi u.
Proof.
 intros (xs&rest&gc&d&init&f&rename&A&B&(gen&limit&k&off&t&L&R&D&I)&N&->) E H.
 destruct (RawBounds.raw_entry xs s 64 A n r u E H) as (j&b&J&F&Fb).
 destruct (RawBar.alloc_start rest gc d _ _ _ _ _ B F H) as (c&G&Fc).
 destruct (RemovedAll.remove_entry off k _ _ _ _ _ R L G H) as (w&Q&Fw).
 pose proof (Named.initial_step gen limit k init _ _ _ _ D I Q) as Init.
 destruct (Named.rename_entry _ _ _ _ _ _ N Init) as (v&Y&Fv).
 exists (j+1),v. split;[lia|]. split;[assumption|congruence].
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
