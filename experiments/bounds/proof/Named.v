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

Section Entry.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s t u:state a c ffi_t).
Lemma bad_fun_return_call (X : state a c ffi_t) dest :
  bad_fun_return (FST (evaluate (@Call a NONE dest NONE, X))) = false.
Proof.
  rewrite ev_call_eq. destruct (find_code _ _ _); [|reflexivity].
  cbn [negb]. rewrite (proj2 (bool_decide_spec (@NONE (prog a * (N * N)) = NONE)) eq_refl). cbn [negb].
  destruct (clock X =? 0)%N; [reflexivity|].
  destruct (evaluate _) as [res s'] eqn:E. destruct (bad_fun_return res) eqn:Eb; [reflexivity|exact Eb].
Qed.


Lemma initial_step gen_gc max_heap k s t ck r u :
 sptree.lookup 0 (code s) = SOME (Seq (stack_remove.init_code gen_gc max_heap k) (Call NONE (inl 64) NONE)) ->
 evaluate (stack_remove.init_code gen_gc max_heap k, set_clock 0 s) = (NONE,t) ->
 evaluate (Call NONE (inl 64) NONE, set_clock ck t) = (r,u) ->
 evaluate (Call NONE (inl 0) NONE, set_clock (ck+1) s) = (r,u).
Proof.
 intros Hl0 Ei E.
 assert (J : clock t = 0).
 { pose proof (evaluate_clock _ _ _ _ Ei) as L. rewrite clock_set_clock in L. lia. }
 assert (Hnt : (@NONE (result a)) <> SOME TimeOut) by discriminate.
 pose proof (evaluate_add_clock ck (stack_remove.init_code gen_gc max_heap k) (set_clock 0 s) NONE t (conj Ei Hnt)) as Ick.
 rewrite clock_set_clock, set_clock_set_clock, J, !N.add_0_l in Ick.
 rewrite ev_call_eq. cbn [find_code]. change (code (set_clock (ck + 1) s)) with (code s). rewrite Hl0.
 cbn [negb]. rewrite (proj2 (bool_decide_spec (@NONE (prog a * (N * N)) = NONE)) eq_refl). cbn [negb].
 change (clock (set_clock (ck + 1) s)) with (ck + 1)%N.
 replace ((ck + 1) =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
 replace (dec_clock (set_clock (ck + 1) s)) with (set_clock ck s)
   by (unfold dec_clock; change (clock (set_clock (ck + 1) s)) with (ck + 1)%N;
       rewrite N.add_sub; reflexivity).
 rewrite (RemovedBase.ev_seq_none _ _ _ _ Ick).
 pose proof (bad_fun_return_call (set_clock ck t) (inl 64)) as Hb.
 rewrite E in Hb. cbn [FST] in Hb. rewrite E,Hb. reflexivity.
Qed.
Definition can_rename (f:sptree.spt N) rest s :=
 BIJ (find_name f) UNIV UNIV /\ ~ use_alloc s /\ ~ use_store s /\ ~ use_stack s /\
 compile s = (fun cfg => rest cfg ∘ stack_names.compile f).
Lemma rename_entry f rest s k r u :
 can_rename f rest s ->
 evaluate (Call NONE (inl 0) NONE, set_clock k s) = (r,u) ->
 exists v, evaluate (Call NONE (inl 0) NONE,set_clock k (rename_state rest f s)) = (r,v) /\ ffi v = ffi u.
Proof.
 intros (HB&H1&H2&H3&H4) E.
 exists (rename_state rest f u). split; [|reflexivity].
 rewrite <- rename_state_with_clock.
 exact (comp_correct f rest (Call NONE (inl 0) NONE) (set_clock k s) r u
      (conj E (conj HB (conj H1 (conj H2 (conj H3 H4)))))).
Qed.
Lemma old_code s p r t :
 (forall n, FST (SND (compile_oracle s n)) = []) ->
 evaluate (p,s) = (r,t) ->
 forall n q, sptree.lookup n (code t) = Some q -> sptree.lookup n (code s) = Some q.
Proof.
 intros C E n q D. destruct (evaluate_code_bitmaps p s r t E) as (k&J&L&_).
 rewrite L in D. apply RawBar.lookup_FOLDL_union_IMP in D as [D|(m&F&D)];[assumption|].
 apply in_map_iff in F as (x&<-&F).
 apply In_GENLIST_iff in F as (i&Z&->).
 change (sptree.lookup n (sptree.fromAList (FST (SND (compile_oracle s i)))) = SOME q) in D.
 rewrite C in D. discriminate.
Qed.
End Entry.
