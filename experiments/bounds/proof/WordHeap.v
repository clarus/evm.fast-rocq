From Galette Require Import Base Classical.
From Stdlib Require Import Setoid.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.examples.machine_code.hoare_triple Require Import set_sep.
From Galette.HOL.src.finite_maps Require Import finite_map alist sptree.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.HOL.src.floating_point Require Import binary_ieee machine_ieee.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.semantics Require fpSem.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.encoders.asm Require asmSem.
From Galette.cakeml.compiler.backend Require Import backend_common labLang.
From Galette.cakeml.compiler.backend.semantics Require Import labSem labProps.
From Galette.cakeml.compiler.backend Require Import stack_to_lab.
From Galette.cakeml.compiler.backend Require Import stackLang.
From Galette.cakeml.compiler.backend Require wordLang stack_alloc stack_remove stack_names
  stack_rawcall data_to_word bvl_to_bvi.
From Galette.cakeml.compiler.backend.semantics Require wordSem targetSem backendProps.
From Galette.cakeml.compiler.backend.semantics Require Import stackSem stackProps.
From Galette.cakeml.compiler.backend.proofs Require stack_allocProof stack_removeProof
  stack_namesProof stack_rawcallProof word_gcFunctions.
From Galette.cakeml.compiler.backend.proofs Require lab_filterProof.
Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
  mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


From Candidate Require Import FlattenSupport.
Lemma STAR_same_memory {A B} (p q : (A * B -> Prop) -> Prop) (m : A -> B) d1 d2 :
 p (fun2set (m,d1)) -> q (fun2set (m,d2)) -> DISJOINT d1 d2 ->
 STAR p q (fun2set (m,d1 UNION d2)).
Proof.
 intros HP HQ HD; unfold STAR; exists (fun2set (m,d1)), (fun2set (m,d2)).
 split; [|auto]; unfold SPLIT; cbn beta iota zeta; split.
 - apply functional_extensionality; intros [x v]; apply propositional_extensionality;
   unfold pred_set.UNION, pred_set.IN; rewrite !fun2set_thm; unfold pred_set.UNION, pred_set.IN; tauto.
 - apply (proj2 (DISJOINT_iff _ _)); pose proof (proj1 (DISJOINT_iff d1 d2) HD) as HDn; intros [x v].
   rewrite !fun2set_thm; unfold pred_set.IN; specialize (HDn x); tauto.
Qed.

From Galette.cakeml.pancake.proofs Require pan_globalsProof.

Section Interval.
Context {a : N}.
Local Open Scope word_scope.
Lemma aligned_interval_addresses (lo hi : word a) :
 good_dimindex a -> byte_aligned lo -> byte_aligned hi -> lo <=+ hi ->
 (fun x => lo <=+ x /\ x <+ hi /\ byte_aligned x) =
 stack_removeProof.addresses lo (w2n (hi-lo) DIV (dimindex a DIV 8)).
Proof.
 intros HG HA HB Hle.
 pose proof (stack_removeProof.byte_aligned_mod lo HG HA) as EA.
 pose proof (stack_removeProof.byte_aligned_mod hi HG HB) as EB.
 apply WORD_LS in Hle.
 set (d := dimindex a DIV 8) in *.
 assert (Hd : d <> 0%N) by (unfold d; destruct HG as [E|E]; rewrite E; discriminate).
 apply N.Div0.mod_divides in EA as [qa EA].
 apply N.Div0.mod_divides in EB as [qb EB].
 assert (Hcount : w2n (hi-lo) DIV d = (qb-qa)%N).
 { rewrite <- (n2w_w2n hi) at 1; rewrite <- (n2w_w2n lo) at 1.
   rewrite stack_removeProof.n2w_sub_N by exact Hle; rewrite stack_removeProof.w2n_n2w_lt by (pose proof (w2n_lt hi); lia).
   rewrite EA, EB, <- N.mul_sub_distr_l, N.mul_comm, N.div_mul by exact Hd; reflexivity. }
 rewrite Hcount, stack_removeProof.addresses_thm.
 apply functional_extensionality; intros x; apply propositional_extensionality; split.
 - intros (Hlox & Hxhi & Hax).
   apply WORD_LS in Hlox; apply WORD_LO in Hxhi.
   pose proof (stack_removeProof.byte_aligned_mod x HG Hax) as EX; fold d in EX.
   apply N.Div0.mod_divides in EX as [qx EX].
   exists (qx-qa)%N; split; [|nia].
   rewrite <- (n2w_w2n x) at 1; rewrite <- (n2w_w2n lo) at 1.
   rewrite (stack_removeProof.bw_d HG), word_mul_n2w, word_add_n2w; f_equal; rewrite EA, EX; nia.
 - intros (i & HX & Hi); split.
   + apply WORD_LS.
     assert (Hval : w2n x = (w2n lo + i*d)%N).
     { rewrite HX, (stack_removeProof.bw_d HG); rewrite <- (n2w_w2n lo) at 1; rewrite word_mul_n2w, word_add_n2w.
       apply stack_removeProof.w2n_n2w_lt; rewrite EA; pose proof (w2n_lt hi); rewrite EB in H; nia. }
     rewrite Hval; lia.
   + split.
     * apply WORD_LO.
       rewrite HX, (stack_removeProof.bw_d HG); rewrite <- (n2w_w2n lo) at 1; rewrite word_mul_n2w, word_add_n2w.
       rewrite stack_removeProof.w2n_n2w_lt by (pose proof (w2n_lt hi); rewrite EA, EB in *; nia).
       rewrite EA, EB; nia.
     * rewrite HX; apply byte_aligned_add; split; [exact HA|].
       rewrite WORD_MULT_COMM; apply pan_globalsProof.byte_aligned_bytes_in_word_mul; exact HG.
Qed.
End Interval.
