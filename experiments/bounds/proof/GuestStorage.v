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
From Candidate Require Import Geometry Heap ReadyMem Prepared.
From InitE.InitE Require Import SourceSemantics Parameters.
From Galette.cakeml.pancake.proofs Require crep_to_loopProof.
Definition memory_ok i (t:Lab) :=
 labSem.shared_mem_domain t = sharedDomain /\
 (forall a, ordinaryDomain a -> labSem.mem t a = crep_to_loopProof.wlab_wloc (sourceMemory a)) /\
 (forall a, (ordinaryDomain UNION free) a -> exists v, labSem.mem t a = Word v) /\
 labSem.be t = false /\ labSem.ffi t = sourceFfi i.
Lemma contents i cfg t s : memory_ok i t -> reflects t s -> storage i cfg s.
Proof.
 intros (Sh&M&NL&B&F) (D&Y&Read&Z&Fee&Heap&Len&St).
 split;[|rewrite St;exact fits].
 unfold GuestWord.valid_initial. split;[exact D|]. split;[exact (eq_trans Y Sh)|].
 split.
 - intros a H. change (stackSem.memory s a = crep_to_loopProof.wlab_wloc (sourceMemory a)).
   rewrite Read by (rewrite D;left;exact H). exact (M a H).
 - split.
   + intros a H. change (mdomain s a) in H. change (exists v, stackSem.memory s a=Word v).
     rewrite Read by exact H. apply NL;rewrite <-D;exact H.
   + split;[exact (eq_trans Z B)|]. split;[exact (eq_trans Fee F)|].
     split.
     * change (FLOOKUP (store s \\ Handler) CurrHeap = Some (Word (n2w sourceBase))).
       rewrite DOMSUB_FLOOKUP_THM. destruct (decide _);[discriminate|exact Heap].
     * split.
       -- change (FLOOKUP (store s \\ Handler) HeapLength = Some (Word (n2w ((stackStart-sourceBase)/2)))).
          rewrite DOMSUB_FLOOKUP_THM. destruct (decide _);[discriminate|exact Len].
       -- split;reflexivity.
Qed.
Theorem stack_ready i cfg t save dsp :
 Installed.requirements sc data_config mh sp off Artifacts.bitmaps canon t save dsp (quiet cfg) ->
 positioned mapping t -> memory_ok i t ->
 WReal.ready_stack i (launch cfg t save dsp) WordChecked.optimized (word_oracle cfg) 92.
Proof.
 intros P R M. apply ready_word;[exact P|].
 exact (contents _ _ _ _ M (held _ _ _ _ _ _ _ _ _ _ P R)).
Qed.
