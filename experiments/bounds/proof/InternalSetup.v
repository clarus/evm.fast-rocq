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
Definition empty_code (co:N -> lab_to_target.config * (list (N * prog 64) * list (word 64))) :=
 forall n, FST (SND (co n)) = [].
Definition first (t:Lab) bm save dsp co : Stack :=
 FST (Physical.full_make_init sc data_config mh sp off bm canon t save dsp co).
Lemma smaller (s:Stack) (u:Stack) co :
 s = stack_allocProof.make_init data_config (fromAList canon) co u ->
 RawBar.LST s -> empty_code co ->
 before_alloc (compile u) s.
Proof. intros -> L O. exact (conj O (conj eq_refl (conj L eq_refl))). Qed.
Lemma reset_raw (u:Stack) dc co xs ys :
 set_code (fromAList xs) (stack_allocProof.make_init dc (fromAList ys) co u) =
 stack_allocProof.make_init dc (fromAList xs) co u.
Proof. reflexivity. Qed.
Local Opaque canon RawBar.tr stack_rawcall.compile.
Lemma allocation (s u:Stack) co :
 s = stack_allocProof.make_init data_config (fromAList canon) co u ->
 u = RawBar.tr (compile u) (gc_fun u) data_config (regs u)
  (stack_allocProof.make_init data_config (fromAList (stack_rawcall.compile canon)) co u) ->
 u = allocated_state (compile u) (gc_fun u) s.
Proof. intros D H. rewrite D. unfold allocated_state,raw_state. rewrite reset_raw. exact H. Qed.
Lemma scratch (s:Stack) : clock s = 0 -> set_clock 0 s = s.
Proof. intro H. rewrite <-H. destruct s;reflexivity. Qed.
Lemma removed_run (s u:Stack) :
 stack_removeProof.state_rel (stack_to_lab.jump sc) off sp s u ->
 RemovedBase.state_rel false off sp s u.
Proof. intros H. exact H. Qed.
Theorem link_initial i (t:Lab) bm save dsp co oracle :
 Installed.requirements sc data_config mh sp off bm canon t save dsp co ->
 empty_code co -> labSem.clock t = 0 ->
 WReal.ready_stack i (first t bm save dsp co) WordChecked.optimized oracle 92 ->
 exists z, fast_pipeline (first t bm save dsp co) z /\ image 7313 z /\
   FlattenSupport.state_rel z t /\ labSem.loc_to_pc 0 0 (labSem.code t) = Some (labSem.pc t).
Proof.
 intros P O T R.
 destruct (Installed.install _ _ _ _ _ _ _ _ _ _ _ P) as
 (si&s2&s3&u&E&L&A&U&D&V&C&Y&B&Z&F&H).
 set (s:=first t bm save dsp co) in *.
 change (s=stack_allocProof.make_init data_config (fromAList canon) co si) in E.
 change (RawBar.LST s) in L.
 change (code s2=fromAList cd2) in D.
 change (s3=rename_state (compile s3) mapping s2) in Z.
 pose proof (smaller s si co E L O) as J.
 pose proof (allocation s si co E A) as Q.
 destruct (known_raw _ _ _ _ R J) as (M&N&W).
 exists s3. split.
 - exists FirstConcrete.schedule,canon,(compile si),(gc_fun si),data_config,s2,mapping,(compile s3).
   split;[exact M|]. split;[exact N|]. split;[exact W|]. split.
   + change (remove_conditions (allocated_state (compile si) (gc_fun si) s) s2).
     exists gen,mh,sp,off,u. split;[apply ordinary_alloc;exact (proj1 J)|].
     split;[rewrite <- Q;apply removed_run;exact U|].
     split;[rewrite D;exact init_entry|]. rewrite scratch by congruence. exact V.
   + exact (conj (conj bij B) Z).
 - split;[|exact (conj F H)].
   rewrite Z. apply renamed_image.
   + rewrite D,cd2_eq. reflexivity.
   + intro n;apply Y,O.
Qed.
