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

Definition data_config := backend.data_conf CompilerConfig.checkpointBackendConfig.
Definition canon := MeasureRaw.code0.
Definition no_new (s:Stack) := forall n, FST (SND (compile_oracle s n)) = [].
Definition before_alloc rest (s:Stack) :=
 no_new s /\ gc_fun s = word_gcFunctions.word_gc_fun data_config /\
 RawBar.LST s /\ compile s = (fun cfg => rest cfg ∘ MAP stack_alloc.prog_comp).
Definition allocated_state rest gc s :=
 let r := raw_state canon s in RawBar.tr rest gc data_config (regs r) r.
Lemma known_compilation i (s:Stack) oracle :
 WReal.ready_stack i s WordChecked.optimized oracle WTarget.frame_peak ->
 code s = fromAList canon /\ use_stack s /\ use_alloc s /\ RawBar.LBD s.
Proof.
 intros (E&I&_).
 split.
 - unfold canon,MeasureRaw.code0. rewrite <- Stack.stackResult_eq. exact E.
 - destruct I as (_&_&_&A&_&C&_&_&_&_&_&_&_&_&B&_).
   split;[exact A|]. split;[exact C|]. unfold RawBar.LBD. lia.
Qed.
Lemma known_raw i (s:Stack) oracle rest :
 WReal.ready_stack i s WordChecked.optimized oracle WTarget.frame_peak ->
 before_alloc rest s ->
 raw_conditions canon s /\ Safe FirstConcrete.schedule s /\ RawBar.CI rest data_config (raw_state canon s).
Proof.
 intros R (U&G&L&P). destruct (known_compilation _ _ _ R) as (H&S&A&B).
 split;[exact (conj MeasureRaw.distinct (conj S H))|].
 split.
 - split;[rewrite H;exact FirstConcrete.charges|exact U].
 - split.
   + change (forall d p, lookup d (fromAList (stack_rawcall.compile canon)) = Some p ->
       d <> gc_stub_location /\ RawBar.fixed_code p = true).
     unfold canon,MeasureRaw.code0. rewrite RawCalls.rawCalls_eq.
     apply RawStatic.no_alloc_lookup. exact MeasureRaw.raw_noalloc.
   + split.
     * intros n k p E. change (is_true (MEM (k,p) (FST (SND (compile_oracle s n))))) in E.
       rewrite U in E. discriminate.
     * exact (conj G (conj A (conj L (conj S (conj B P))))).
Qed.
