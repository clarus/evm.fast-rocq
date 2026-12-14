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
From Candidate Require Import InitKnown.
From Galette.cakeml.compiler.backend.proofs Require stack_allocProof stack_removeProof.
From Galette.cakeml.compiler.backend.semantics Require labSem labProps.
From Candidate Require FlattenSupport.
From InitE.Baseline Require Artifacts.
From Candidate Require Import InternalSetup.
From Candidate Require ReadyWord GuestWord.
From Galette.cakeml.compiler.backend.proofs Require data_to_word_gcProof.
Definition word_oracle (cfg:lab_to_target.config) (_:N) :
 (N * lab_to_target.config) * list (N * (N * wordLang.prog 64)) :=
 (LENGTH Artifacts.bitmaps,cfg,[]).
Definition quiet (cfg:lab_to_target.config) (_:N) :
 lab_to_target.config * (list (N * prog 64) * list (word 64)) :=
 (cfg,([],[])).
Definition launch cfg t save dsp := InternalSetup.first t Artifacts.bitmaps save dsp (quiet cfg).
Definition storage i cfg (s:Stack) :=
 GuestWord.valid_initial i (wordSem.set_code (fromAList FrontendWords.words)
       (WReal.make_word s WordChecked.optimized (word_oracle cfg))) /\
 3801 <= LENGTH (stack s).
Lemma bits : FST Stack.stackResult = Artifacts.bitmaps.
Proof. vm_cast_no_check (eq_refl Artifacts.bitmaps). Qed.
From Candidate Require AtEntry.
Theorem ready_word i cfg t save dsp :
 Installed.requirements sc data_config mh sp off Artifacts.bitmaps canon t save dsp (quiet cfg) ->
 storage i cfg (launch cfg t save dsp) ->
 WReal.ready_stack i (launch cfg t save dsp) WordChecked.optimized (word_oracle cfg) 92.
Proof.
 intros P (M&L).
 destruct (AtEntry.profile _ _ _ _ _ _ _ _ _ _ _ P) as (s&u&X&Y&Bits&Profile).
 assert (E:launch cfg t save dsp=s) by (unfold launch,InternalSetup.first;rewrite X;reflexivity).
 split.
 - rewrite Stack.stackResult_eq. reflexivity.
 - split.
   + rewrite E. apply (ReadyWord.IMP_init_state_ok CompilerConfig.ac CompilerConfig.regs Artifacts.bitmaps
      (List.tl Artifacts.bitmaps) (word_oracle cfg) (quiet cfg) sc data_config mh sp off canon t save dsp s u).
     split;[reflexivity|]. split;[reflexivity|]. split;[exact (proj1 P)|].
     split;[intro n; repeat split;reflexivity|]. split;[reflexivity|exact X].
   + split.
     * rewrite E,Y,Stack.stackResult_eq,bits. change (is_true (isPREFIX Artifacts.bitmaps (bitmaps u))). rewrite Bits.
       apply isPREFIX_REFL.
     * split;[exact M|]. split;[|exact L].
       apply data_to_word_gcProof.gc_fun_const_ok_word_gc_fun.
Qed.
