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
From InitE.Target Require RegisterNameFacts.
From Galette.cakeml.compiler.backend Require data_to_word bvl_to_bvi.
From Candidate Require Import ReadyImage.
From Candidate Require Physical Installed.
Definition sc := backend.stack_conf CompilerConfig.checkpointBackendConfig.
Definition sp := asm.reg_count CompilerConfig.ac - (LENGTH (asm.avoid_regs CompilerConfig.ac)+3).
Definition off := asm.addr_offset CompilerConfig.ac.
Definition gen := stack_to_lab.is_gen_gc (data_to_word.gc_kind data_config).
Definition mh := 2 * data_to_word.max_heap_limit 64 data_config - 1.
Definition cd1 := stack_alloc.compile data_config (stack_rawcall.compile canon).
Definition cd2 := stack_remove.compile (stack_to_lab.jump sc) off gen mh sp bvl_to_bvi.InitGlobals_location cd1.
Lemma cd1_eq : cd1 = StackAllocation.allocated.
Proof.
 unfold cd1,canon,MeasureRaw.code0. rewrite RawCalls.rawCalls_eq.
 exact StackAllocation.allocated_eq.
Qed.
Lemma cd2_eq : cd2 = StackRemoval.removed.
Proof. unfold cd2. rewrite cd1_eq. exact StackRemoval.removed_eq. Qed.
Lemma init_entry : lookup 0 (fromAList cd2) =
 Some (Seq (stack_remove.init_code gen mh sp) (Call None (inl 64) None)).
Proof. rewrite lookup_fromAList;reflexivity. Qed.
Lemma labcode : stack_to_lab.compile sc data_config mh sp off canon =
 MAP stack_to_lab.prog_to_section StackNames.renamed.
Proof.
 change (MAP stack_to_lab.prog_to_section (stack_names.compile mapping cd2) =
       MAP stack_to_lab.prog_to_section StackNames.renamed).
 rewrite cd2_eq. rewrite <-StackNames.renamed_eq;reflexivity.
Qed.
Theorem bij : BIJ (find_name mapping) UNIV UNIV.
Proof. exact RegisterNameFacts.riscv_names_bijective. Qed.
Eval vm_compute in (sp,mh,gen).
Lemma static : Physical.good_code sp canon.
Proof.
 unfold Physical.good_code.
 split;[exact MeasureRaw.distinct|].
 split;[vm_cast_no_check (eq_refl true)|].
 split;[vm_cast_no_check (eq_refl true)|].
 split;vm_cast_no_check (eq_refl true).
Qed.
