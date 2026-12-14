(** Adapted from Galette word_to_wordProof, using the concrete finite witness. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import list_to_set.
From Galette.HOL.src.list.src.rich_list Require Import lastn.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words byte.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist sptree.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.misc.misc Require Import fromList2.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend.reg_alloc Require Import reg_alloc.
From Galette.cakeml.compiler.backend Require Import backend_common stackLang wordLang word_alloc
  word_simp word_inst word_cse word_copy word_unreach word_remove word_to_word.
From Galette.cakeml.compiler.backend.semantics Require Import wordSem wordConvs.
From Galette.cakeml.compiler.backend.semantics.wordProps Require Import
  consts consts_with clock dec_clock code stack_swap.
From Candidate Require Import PermLight.
From Galette.cakeml.compiler.backend.proofs Require Import word_simpProof word_instProof word_cseProof
  word_copyProof word_unreachProof word_removeProof wordConvsProof.
From Candidate Require Import RegisterProof.
Open Scope N_scope.


From Candidate Require Import WordSimulation.
From Galette.cakeml.pancake.proofs Require Import loop_to_wordProof.
From Galette.cakeml.pancake.proofs Require crep_to_loopProof.
From Candidate Require Import BankWord GuestWord Daylight.
From InitE.Compilation Require Import FrontendWords CompilerConfig.
From InitE.InitE Require Import SourceSemantics.
From InitE.Guest Require Import HostMemory.
From Candidate Require Import Tight.

Section Single.
Context {a : N} {c ffi_t : Type}.
Local Abbreviation state := (wordSem.state a c ffi_t).
Theorem optimized_run : forall wconf (acomf : asm_config a) wprog0 col wprog (s t : state) start,
  word_to_word.compile wconf acomf wprog0 = (col, wprog) /\
  gc_fun_const_ok (gc_fun s) /\
  no_install_code (fromAList wprog0) /\ no_alloc_code (fromAList wprog0) /\
  no_install_code (code s) /\ no_alloc_code (code s) /\
  no_mt_code (fromAList wprog0) /\
  ALL_DISTINCT (MAP FST wprog0) /\ stack s = [] /\
  code t = fromAList wprog /\ lookup 0 (locals t) = SOME (Loc 1 0) /\
  t = set_code (code t) s /\
  code s = fromAList wprog0 ->
  forall k, fst (evaluate (Call NONE (SOME start) [0] NONE, set_clock k s)) <> SOME Error ->
     fst (evaluate (Call NONE (SOME start) [0] NONE, set_clock k t)) = fst (evaluate (Call NONE (SOME start) [0] NONE, set_clock k s)) /\
     ffi (snd (evaluate (Call NONE (SOME start) [0] NONE, set_clock k t))) = ffi (snd (evaluate (Call NONE (SOME start) [0] NONE, set_clock k s))).
Proof.
  intros wconf acomf wprog0 col wprog s t start
    (Hc & Hg & Hi0 & Ha0 & Hi & Ha & Hm0 & Hdst & Hst & Htc & _ & Ht & Hsc).
  pose proof (no_mt_code_rel_ext _ _ (conj Hm0 (code_rel_ext_word_to_word _ _ _ _ _ Hc))) as Hcr.
  assert (Hdom : domain (fromAList wprog0) = domain (fromAList wprog)).
  { unfold word_to_word.compile in Hc.
    pose proof (LENGTH_next_n_oracle (LENGTH wprog0) (col_oracle wconf)) as Hl.
    destruct (next_n_oracle (LENGTH wprog0) (col_oracle wconf)) as [orc col0]. cbn [fst] in Hl.
    assert (Hw : wprog = MAP (full_compile_single (two_reg_arith acomf) (reg_count acomf - (5 + LENGTH (avoid_regs acomf)))
                                (reg_alg wconf) acomf) (ZIP (wprog0, orc)))
      by (change (pair col0 (MAP (full_compile_single (two_reg_arith acomf) (reg_count acomf - (5 + LENGTH (avoid_regs acomf)))
                                (reg_alg wconf) acomf) (ZIP (wprog0, orc))) = (col, wprog)) in Hc; congruence).
    rewrite Hw, !domain_fromAList. apply functional_extensionality; intros x.
    rewrite MAP_fst_compile_ZIP by exact Hl. reflexivity. }
  set (prog := @Call a NONE (SOME start) [0] NONE).
  assert (Hk : forall k, fst (evaluate (prog, set_clock k s)) <> SOME Error ->
            fst (evaluate (prog, set_clock k t)) = fst (evaluate (prog, set_clock k s)) /\
            ffi (snd (evaluate (prog, set_clock k t))) = ffi (snd (evaluate (prog, set_clock k s)))).
  { intros k Hne.
    destruct (panLang_compile_word_to_word_thm (set_clock k s) (fromAList wprog) start) as (perm & _ & H).
    { cbn [code set_clock gc_fun]. rewrite Hsc. repeat split; try assumption; rewrite <- Hsc; assumption. }
    cbv zeta in H. fold prog in H.
    pose proof (permute_swap_lemma3 prog (set_clock k s) perm) as H3.
    destruct (evaluate (prog, set_clock k s)) as [r s1] eqn:E. cbn [fst] in Hne.
    destruct (H3 ltac:(split; [exact Hne|]; cbn [code set_clock wordSem.stack]; rewrite Hst;
                       repeat split; try assumption; unfold prog, no_alloc, no_install; cbn [not_created_subprogs];
                       repeat split; discriminate)) as (perm' & stack' & E3 & _).
    rewrite E3 in H. destruct (bool_decide (r = SOME Error)) eqn:Eb.
    { exfalso. apply bool_decide_spec in Eb. contradiction. }
    replace (set_clock k t) with (set_code (fromAList wprog) (set_clock k s)) by (rewrite Ht; rewrite Htc; reflexivity).
    destruct (evaluate (prog, set_code (fromAList wprog) (set_clock k s))) as [r1 t1].
    destruct H as (-> & _ & Hf & _). split; [reflexivity|]. exact Hf. }
  exact Hk.
Qed.
End Single.
