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


From Candidate Require Import StackLink RawLimit.
From Candidate Require RawCallsPrice.

From InitE.Compilation Require CompilerConfig FrontendWords.
From Galette.cakeml.compiler.backend Require backend word_to_stack stack_to_lab.
From Galette.cakeml.compiler.backend.proofs Require word_gcFunctions.
From Candidate Require WordChecked Stack WTarget MeasureRaw FirstConcrete RawStatic RawCalls MeasureAlloc StackAllocation.
From Candidate Require Import RawBarPrice.

From Candidate Require Import ReadyRaw.
From Candidate Require StackNames StackRemoval MeasureStack.
Lemma alloc_map (xs:list (N * prog 64)) :
 fromAList (stack_alloc.compile data_config (toAList (fromAList xs))) =
 fromAList (stack_alloc.compile data_config xs).
Proof.
 apply spt_eq_thm; [split;apply wf_fromAList|].
 intros k. rewrite !lookup_fromAList. unfold stack_alloc.compile.
 rewrite !ALOOKUP_APPEND.
 assert (T : @stack_alloc.prog_comp 64 = fun '(n,p) => (n,FST (stack_alloc.comp n (stack_alloc.next_lab p 2) p))) by reflexivity.
 rewrite T,!ALOOKUP_MAP_2,ALOOKUP_toAList,lookup_fromAList. reflexivity.
Qed.
Lemma known_alloc rest gc (s:Stack) :
 code (allocated_state rest gc s) = fromAList StackAllocation.allocated.
Proof.
 change (fromAList (stack_alloc.compile data_config
   (toAList (fromAList (stack_rawcall.compile canon)))) = fromAList StackAllocation.allocated).
 rewrite alloc_map. unfold canon,MeasureRaw.code0,data_config.
 rewrite RawCalls.rawCalls_eq,StackAllocation.allocated_eq. reflexivity.
Qed.
Lemma ordinary_alloc rest gc (s:Stack) : no_new s -> Clean (allocated_state rest gc s).
Proof.
 intro H. split.
 - rewrite known_alloc. apply RawStatic.ordinary_lookup,MeasureAlloc.ordinary_code.
 - intro n. change (MAP stack_alloc.prog_comp (FST (SND (compile_oracle s n))) = []).
   rewrite H; reflexivity.
Qed.
Definition mapping := stack_to_lab.reg_names (backend.stack_conf CompilerConfig.checkpointBackendConfig).
Lemma names_map (xs:list (N * prog 64)) :
 fromAList (stack_names.compile mapping (toAList (fromAList xs))) =
 fromAList (stack_names.compile mapping xs).
Proof.
 apply spt_eq_thm; [split;apply wf_fromAList|].
 intros k. rewrite !lookup_fromAList. unfold stack_names.compile.
 assert (T : @stack_names.prog_comp 64 N mapping = fun '(n,p) => (n,stack_names.comp mapping p)) by reflexivity.
 rewrite T,!ALOOKUP_MAP_2,ALOOKUP_toAList,lookup_fromAList. reflexivity.
Qed.
Lemma known_names rename (s:Stack) : code s = fromAList StackRemoval.removed ->
 code (rename_state rename mapping s) = fromAList StackNames.renamed.
Proof.
 intro H. change (fromAList (stack_names.compile mapping (toAList (code s))) = fromAList StackNames.renamed).
 rewrite H,names_map. unfold mapping. rewrite StackNames.renamed_eq;reflexivity.
Qed.
Lemma renamed_image rename (s:Stack) : code s = fromAList StackRemoval.removed ->
 no_new s -> image 7313 (rename_state rename mapping s).
Proof.
 intros D H. pose proof (known_names rename s D) as F. split.
 - rewrite F; exact MeasureStack.fits_renamed.
 - split.
   + intro n. change (stack_names.compile mapping (FST (SND (compile_oracle s n))) = []).
     rewrite H. reflexivity.
   + exists (find_name mapping 1). rewrite F,<-StackNames.renamed_eq,<-StackRemoval.removed_eq.
     rewrite lookup_fromAList. reflexivity.
Qed.
