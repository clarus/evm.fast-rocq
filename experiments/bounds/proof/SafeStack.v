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


From Galette.cakeml.compiler.backend.proofs Require Import stack_namesProof.
Theorem rename_back {a : N} {cfg_t ffi_t : Type} (f : sptree.spt N)
    (code0 : list (N * prog a)) (oracle : N -> cfg_t * (list (N * prog a) * list (word a)))
    (s : state a cfg_t ffi_t) :
  ~ use_alloc s /\ ~ use_store s /\ ~ use_stack s /\
  BIJ (find_name f) UNIV UNIV /\ ALL_DISTINCT (MAP FST code0) /\
  code s = sptree.fromAList (stack_names.compile f code0) /\
  compile_oracle s = (I ## (stack_names.compile f ## I)) ∘ oracle ->
  rename_state (compile s) f (make_init f (sptree.fromAList code0) oracle s) = s.
Proof.
  intros (H1 & H2 & H3 & HB & _ & Hc & Ho).
  unfold make_init, rename_state.
  apply stack_namesProof.state_ext; cbn [regs fp_regs store stack stack_space memory mdomain sh_mdomain bitmaps compile
       compile_oracle code_buffer data_buffer gc_fun use_stack use_store use_alloc clock code
       ffi ffi_save_regs be set_ffi_save_regs set_compile_oracle set_compile set_regs set_code];
    try reflexivity.
  - apply MAP_KEYS_BIJ_LINV, HB.
  - symmetry; exact Ho.
  - rewrite Hc. apply sptree.spt_eq_thm; [split; apply sptree.wf_fromAList|]. intros n.
    rewrite lookup_rename_code, !sptree.lookup_fromAList.
    unfold stack_names.compile; assert (Hp : @prog_comp a N f = (fun '(n,p) => (n,stack_names.comp f p))) by reflexivity. rewrite Hp, ALOOKUP_MAP_2. reflexivity.
  - rewrite <- IMAGE_COMPOSE.
    replace (find_name f ∘ LINV (find_name f) UNIV) with (fun x : N => x); [apply IMAGE_ID|].
    apply functional_extensionality; intros x; symmetry; apply (BIJ_LINV_INV _ _ _ HB); exact Logic.I.
Qed.
