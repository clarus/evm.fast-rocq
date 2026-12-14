From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words byte alignment.
From Galette.HOL.src.n_bit.words Require Import lemmas fcp_defs.
From Galette.HOL.src.num.extra_theories Require Import bit.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.HOL.src.finite_maps Require sptree.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require Import backend_common stackLang data_to_word.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.semantics Require wordSem.
From Galette.cakeml.compiler.backend.semantics Require Import stackSem stackProps.
From Galette.cakeml.compiler.backend Require Import stack_alloc.
From Galette.cakeml.compiler.backend.proofs Require Import word_gcFunctions.
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.


From Galette.cakeml.compiler.backend.proofs Require stack_allocProof.
From Candidate Require RawBar.
Section Back.
Context {a:N} {cfg_t ffi_t:Type}.
Local Abbreviation state := (stackSem.state a cfg_t ffi_t).
Ltac nf_fields :=
  cbn [regs fp_regs store stack stack_space memory mdomain sh_mdomain bitmaps stackSem.compile
       compile_oracle code_buffer data_buffer gc_fun use_stack use_store use_alloc clock code
       ffi ffi_save_regs be set_regs set_memory set_clock set_store_fld set_stack
       set_code set_gc_fun set_use_alloc set_use_stack set_use_store set_compile set_compile_oracle
       set_bitmaps set_data_buffer set_code_buffer set_ffi set_fp_regs set_stack_space set_mdomain
       set_sh_mdomain set_be set_ffi_save_regs].

Theorem alloc_back : forall (code0:list (N * prog a)) oracle (s:state) c,
  use_stack s /\ use_store s /\ ~ use_alloc s /\ code s = fromAList (compile c code0) /\
  compile_oracle s = (I ## (MAP prog_comp ## I)) ∘ oracle ->
  s = RawBar.tr (stackSem.compile s) (gc_fun s) c (regs s)
     (stack_allocProof.make_init c (fromAList code0) oracle s).
Proof.
  intros code0 oracle s c (Hus & Hust & Hua & Hc & Ho).
  unfold stack_allocProof.make_init, RawBar.tr, RawBar.frame. apply RawBar.state_ext; nf_fields; try reflexivity.
  - exact Ho.
  - exact Hus.
  - exact Hust.
  - apply Bool.not_true_iff_false. exact Hua.
  - rewrite Hc. apply sptree.spt_eq_thm; [split; apply sptree.wf_fromAList|]. intros k.
    rewrite !sptree.lookup_fromAList. unfold compile. rewrite !ALOOKUP_APPEND.
    destruct (ALOOKUP (stubs c) k); [reflexivity|].
    rewrite !stack_allocProof.prog_comp_lambda, !ALOOKUP_MAP_2, sptree.ALOOKUP_toAList, sptree.lookup_fromAList. reflexivity.
Qed.
End Back.
