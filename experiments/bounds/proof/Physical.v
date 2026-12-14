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
Definition halt_assum (ffi_t c : Type) {a : N} (code0 : spt (stackLang.prog a)) : Prop :=
  forall s : stackSem.state a c ffi_t,
    subspt code0 (code s) /\ clock s <> 0 ->
    exists t, evaluate (Call NONE (inl 1) NONE, s) = (SOME (Halt (Word (n2w 0))), t) /\
              ffi t = ffi s /\ clock t = clock s - 1.

Section Initialization.
Context {a : N} {c ffi_t : Type}.
Local Opaque stackSem.evaluate.

#[local] Instance init_store_inhabited : Inhabited (fmap store_name (word_loc a)) := FEMPTY.
#[local] Instance init_data_buffer_inhabited : Inhabited (buffer a a) :=
  wordSem.mk_buffer (n2w 0) [] 0.

(** Fields omitted from HOL's record literal have value [ARB]. *)
(*! HOL "cakeml/compiler/backend/proofs/stack_to_labProofScript.sml" "make_init_def" *)
Definition make_init (code0 : spt (prog a))
    (coracle : N -> c * (list (N * prog a) * list (word a)))
    (regs0 : list N) (save_regs : N -> Prop) (s : labSem.state a c ffi_t)
    : stackSem.state a c ffi_t :=
  stackSem.mk_state
    (FEMPTY |++ MAP (fun r => (r, read_reg r s)) regs0) FEMPTY
    ARB ARB ARB (labSem.mem s) (labSem.mem_domain s) (labSem.shared_mem_domain s)
    ARB (fun c0 p => labSem.compile s c0 (MAP prog_to_section p)) coracle
    (labSem.code_buffer s) ARB ARB false false false (labSem.clock s) code0
    (labSem.ffi s) save_regs (labSem.be s).

(*! HOL "cakeml/compiler/backend/proofs/stack_to_labProofScript.sml" "full_make_init_def" *)
Definition full_make_init (stack_conf : stack_to_lab.config) (data_conf : data_to_word.config)
    (max_heap sp : N) (offset : word a * word a) (bitmaps0 : list (word a))
    (code0 : list (N * prog a)) (s4 : labSem.state a c ffi_t) (save_regs : N -> Prop)
    (data_sp : N) (coracle : N -> c * (list (N * prog a) * list (word a)))
    : stackSem.state a c ffi_t * option (stackSem.state a c ffi_t) :=
  let ggc := is_gen_gc (data_to_word.gc_kind data_conf) in
  let jump0 := stack_to_lab.jump stack_conf in
  let code1 : list (N * prog a) := stack_alloc.compile data_conf (stack_rawcall.compile code0) in
  let code2 : list (N * prog a) := stack_remove.compile jump0 offset ggc max_heap sp bvl_to_bvi.InitGlobals_location code1 in
  let code3 : spt (prog a) := fromAList (stack_names.compile (reg_names stack_conf) code2) in
  let coracle1 : N -> c * (list (N * prog a) * list (word a)) := (I ## (MAP stack_alloc.prog_comp ## I)) ∘ coracle in
  let coracle2 : N -> c * (list (N * prog a) * list (word a)) := (I ## (MAP (stack_remove.prog_comp jump0 offset sp) ## I)) ∘ coracle1 in
  let coracle3 : N -> c * (list (N * prog a) * list (word a)) := (I ## (stack_names.compile (reg_names stack_conf) ## I)) ∘ coracle2 in
  let s3 : stackSem.state a c ffi_t := make_init code3 coracle3 (MAP (stack_names.find_name (reg_names stack_conf)) [2;3;4]) save_regs s4 in
  let s2 : stackSem.state a c ffi_t := stack_namesProof.make_init (reg_names stack_conf) (fromAList code2) coracle2 s3 in
  let s1 : stackSem.state a c ffi_t := stack_removeProof.make_init_any ggc max_heap bitmaps0 data_sp coracle1 jump0 offset sp (fromAList code1) s2 in
  (stack_allocProof.make_init data_conf (fromAList code0) coracle s1,
   stack_removeProof.make_init_opt ggc max_heap bitmaps0 data_sp coracle1 jump0 offset sp (fromAList code1) s2).

Local Open Scope word_scope.
(*! HOL "cakeml/compiler/backend/proofs/stack_to_labProofScript.sml" "memory_assumption_def" *)
Definition memory_assumption (rnames : spt N) (bitmaps0 : list (word a)) (data_sp : N)
    (t : labSem.state a c ffi_t) : Prop :=
  exists ptr2 ptr3 ptr4 bitmap_ptr,
    read_reg (stack_names.find_name rnames 2) t = Word ptr2 /\
    read_reg (stack_names.find_name rnames 3) t = Word ptr3 /\
    read_reg (stack_names.find_name rnames 4) t = Word ptr4 /\
    labSem.mem t ptr2 = Word bitmap_ptr /\
    labSem.mem t (ptr2 + bytes_in_word)%w =
      Word (bitmap_ptr + bytes_in_word * n2w (LENGTH bitmaps0))%w /\
    labSem.mem t (ptr2 + n2w 2 * bytes_in_word)%w =
      Word (bitmap_ptr + bytes_in_word * n2w data_sp + bytes_in_word * n2w (LENGTH bitmaps0))%w /\
    labSem.mem t (ptr2 + n2w 3 * bytes_in_word)%w = Word (wordSem.position (labSem.code_buffer t)) /\
    labSem.mem t (ptr2 + n2w 4 * bytes_in_word)%w =
      Word (wordSem.position (labSem.code_buffer t) + n2w (wordSem.space_left (labSem.code_buffer t)))%w /\
    wordSem.buffer_buffer (labSem.code_buffer t) = [] /\
    ptr2 <=+ ptr4 /\ byte_aligned ptr2 /\ byte_aligned ptr4 /\ byte_aligned bitmap_ptr /\
    n2w 1024 * bytes_in_word <=+ ptr4 - ptr2 /\
    STAR (STAR (word_list bitmap_ptr (MAP Word bitmaps0))
       (word_list_exists (bitmap_ptr + bytes_in_word * n2w (LENGTH bitmaps0))%w data_sp))
      (word_list_exists ptr2 (w2n (- n2w 1 * ptr2 + ptr4)%w DIV w2n (bytes_in_word : word a)))
      (fun2set (labSem.mem t, labSem.mem_domain t)).

Local Close Scope word_scope.
(*! HOL "cakeml/compiler/backend/proofs/stack_to_labProofScript.sml" "halt_assum_lemma" *)
Theorem halt_assum_lemma : forall f jump0 off gen max_heap k l (code0 : list (N * prog a)),
  halt_assum ffi_t c (fromAList (stack_names.compile f
    (stack_remove.compile jump0 off gen max_heap k l code0))).
Proof.
  intros f jump0 off gen max_heap k l code0 s (Hs & Hclk).
  assert (Hl : lookup 1 (code s) =
    SOME (Seq (Inst (Const (stack_names.find_name f 1) (n2w 0)))
               (stackLang.Halt (stack_names.find_name f 1)))).
  { apply (proj1 (subspt_lookup _ _) Hs).
    rewrite lookup_fromAList. reflexivity. }
  rewrite evaluate_eqn. cbn [evaluate_body find_code]. rewrite Hl.
  assert (Ec : (clock s =? 0) = false) by (apply N.eqb_neq; exact Hclk).
  match goal with |- context [bool_decide ?P] =>
    replace (bool_decide P) with true by (symmetry; apply bool_decide_spec; reflexivity) end.
  rewrite Ec; cbn [negb]. rewrite fix_clock_evaluate.
  rewrite evaluate_eqn; cbn [evaluate_body]. rewrite fix_clock_evaluate.
  rewrite evaluate_eqn; cbn [evaluate_body inst stackSem.assign stackSem.word_exp].
  rewrite evaluate_eqn; cbn [evaluate_body].
  unfold stackSem.get_var, stackSem.set_var. cbn [stackSem.set_regs stackSem.regs].
  rewrite FLOOKUP_UPDATE. destruct (decide (stack_names.find_name f 1 = stack_names.find_name f 1)); [|contradiction].
  cbn [bad_fun_return]. eexists. split; [reflexivity|]. split; reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_to_labProofScript.sml" "FLOOKUP_regs" *)
Theorem FLOOKUP_regs {B : Type} : forall regs0 n v (f : B) (s : labSem.state a c ffi_t),
  FLOOKUP (FEMPTY |++ MAP (fun r => (r, read_reg r s)) regs0) n = SOME v -> read_reg n s = v.
Proof.
  intros regs0. induction regs0 using List.rev_ind; intros n v f s H.
  - discriminate H.
  - rewrite map_app, FUPDATE_LIST_APPEND in H.
    change (FLOOKUP ((FEMPTY |++ MAP (fun r => (r, read_reg r s)) regs0) |+ (x, read_reg x s)) n = SOME v) in H.
    rewrite FLOOKUP_UPDATE in H. destruct (decide (x = n)) as [->|Hne].
    + injection H as <-. reflexivity.
    + exact (IHregs0 n v f s H).
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_to_labProofScript.sml" "state_rel_make_init" *)
Theorem state_rel_make_init : forall code0 coracle regs0 save_regs (s : labSem.state a c ffi_t),
  state_rel (make_init code0 coracle regs0 save_regs s) s <->
  (forall n prog0, lookup n code0 = SOME prog0 ->
    call_args prog0 (ptr_reg s) (len_reg s) (ptr2_reg s) (len2_reg s) (link_reg s) /\
    exists pc0, code_installed pc0
      (append (FST (flatten true prog0 n (stack_alloc.next_lab prog0 2) [] []))) (labSem.code s) /\
      loc_to_pc n 0 (labSem.code s) = SOME pc0) /\
  ~ failed s /\
  labSem.compile_oracle s = (fun n => let '(cfg, (p, _)) := coracle n in (cfg, MAP prog_to_section p)) /\
  (forall k, let '(cfg, (ps, _)) := coracle k in
    EVERY (fun '(n, p) =>
      call_args p (ptr_reg s) (len_reg s) (ptr2_reg s) (len2_reg s) (link_reg s) &&
      EVERY (fun '(l1, l2) => (l1 =? n) && negb (l2 =? 0) && negb (l2 =? 1)) (extract_labels p) &&
      ALL_DISTINCT (extract_labels p)) ps /\ ALL_DISTINCT (MAP FST ps)) /\
  link_reg s <> len_reg s /\ link_reg s <> ptr_reg s /\
  link_reg s <> len2_reg s /\ link_reg s <> ptr2_reg s /\
  ~ (link_reg s IN save_regs) /\
  domain code0 = set (MAP Section_num (labSem.code s)) /\
  EVERY sec_labels_ok (labSem.code s) /\
  (forall k i n, k IN save_regs -> io_regs s n i k = NONE) /\
  (forall k n, k IN save_regs -> cc_regs s n k = NONE) /\
  (forall x, x IN mem_domain s -> w2n x MOD (dimindex a DIV 8) = 0) /\
  (forall x, x IN shared_mem_domain s -> w2n x MOD (dimindex a DIV 8) = 0) /\
  good_dimindex a.
Proof.
  intros. unfold state_rel, make_init.
  cbn [stackSem.regs stackSem.fp_regs stackSem.memory stackSem.mdomain stackSem.sh_mdomain
    stackSem.be stackSem.ffi stackSem.clock stackSem.code stackSem.ffi_save_regs
    stackSem.code_buffer stackSem.compile stackSem.compile_oracle stackSem.use_stack
    stackSem.use_store stackSem.use_alloc].
  assert (Hr : forall n v, FLOOKUP (FEMPTY |++ MAP (fun r => (r, read_reg r s)) regs0) n = SOME v ->
      labSem.regs s n = v).
  { intros n v H. exact (FLOOKUP_regs regs0 n v tt s H). }
  assert (Hfp : forall n v, FLOOKUP (FEMPTY : fmap N word64) n = SOME v -> labSem.fp_regs s n = v).
  { intros n v H. discriminate H. }
  intuition; discriminate.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_to_labProofScript.sml" "MAP_FST_compile_compile" *)
Lemma MAP_FST_compile_compile : forall jump0 off gen max_heap k dc (cd : list (N * prog a)),
 MAP FST (stack_remove.compile jump0 off gen max_heap k bvl_to_bvi.InitGlobals_location
   (stack_alloc.compile dc (stack_rawcall.compile cd))) = 0 :: 1 :: 2 :: gc_stub_location :: MAP FST cd.
Proof.
 intros. unfold stack_remove.compile, stack_remove.init_stubs, stack_alloc.compile, stack_alloc.stubs,
   stack_rawcall.compile. cbv zeta.
 rewrite !map_app, !map_map. cbn [MAP FST stack_remove.prog_comp stack_alloc.prog_comp APPEND].
 do 4 f_equal. apply map_ext. intros [n p]. reflexivity.
Qed.
(** HOL rebinds [next_lab_non_zero]; retain the earlier Rocq declaration. *)
(*! HOL "cakeml/compiler/backend/proofs/stack_to_labProofScript.sml" "next_lab_non_zero" 3211 *)
Lemma next_lab_non_zero_rebound : forall p : prog a,
  1 <= stack_alloc.next_lab p 1 /\ 2 <= stack_alloc.next_lab p 2.
Proof. intros; split; rewrite stack_allocProof.next_lab_EQ_MAX, MAX_max; lia. Qed.
(** HOL repeats [MAP_prog_to_section_FST] here; reuse its earlier port. *)
(*! HOL "cakeml/compiler/backend/proofs/stack_to_labProofScript.sml" "extract_label_store_list_code" *)
Lemma extract_label_store_list_code : forall ad t (ls : list (word a + N)),
 extract_labels (stack_remove.store_list_code ad t ls) = [].
Proof.
 intros ad t ls. induction ls as [|[w|i] ls IH];
  cbn [stack_remove.store_list_code extract_labels list_Seq]; rewrite ?IH; reflexivity.
Qed.
Lemma gc_code_labels_empty (dc : data_to_word.config) : extract_labels (@stack_alloc.word_gc_code a dc) = [].
Proof. unfold stack_alloc.word_gc_code. destruct (data_to_word.gc_kind dc) as [| |sizes]; try destruct sizes; cbn [stack_alloc.memcpy_code stack_alloc.clear_top_inst stack_alloc.word_gc_move_code stack_alloc.word_gc_move_list_code stack_alloc.word_gc_move_loop_code stack_alloc.word_gc_move_bitmap_code stack_alloc.word_gc_move_bitmaps_code stack_alloc.word_gc_move_roots_bitmaps_code stack_alloc.word_gen_gc_move_code stack_alloc.word_gen_gc_partial_move_code stack_alloc.word_gen_gc_move_bitmap_code stack_alloc.word_gen_gc_partial_move_bitmap_code stack_alloc.word_gen_gc_move_bitmaps_code stack_alloc.word_gen_gc_partial_move_bitmaps_code stack_alloc.word_gen_gc_move_roots_bitmaps_code stack_alloc.word_gen_gc_partial_move_roots_bitmaps_code stack_alloc.word_gen_gc_move_list_code stack_alloc.word_gen_gc_partial_move_list_code stack_alloc.word_gen_gc_move_data_code stack_alloc.word_gen_gc_partial_move_ref_list_code stack_alloc.word_gen_gc_partial_move_data_code stack_alloc.word_gen_gc_move_refs_code stack_alloc.word_gen_gc_move_loop_code stack_alloc.word_gc_partial_or_full stack_alloc.SetNewTrigger stack_alloc.word_gc_code extract_labels list_Seq APPEND]; reflexivity. Qed.

Lemma init_code_labels_empty gen mh k : extract_labels (@stack_remove.init_code a gen mh k) = [].
Proof.
 unfold stack_remove.init_code; cbv zeta.
 cbn [extract_labels list_Seq stack_remove.init_memory].
 rewrite extract_label_store_list_code. reflexivity.
Qed.
Definition initial_prog_labels (np : N * prog a) : bool :=
 let (n,p) := np in EVERY (fun '(l1,l2) => (l1 =? n) && negb (l2 =? 0) && negb (l2 =? 1)) (extract_labels p) && ALL_DISTINCT (extract_labels p).
Lemma initial_prog_labels_alloc np : initial_prog_labels np -> initial_prog_labels (stack_alloc.prog_comp np).
Proof.
 destruct np as [n p]. unfold initial_prog_labels, stack_alloc.prog_comp.
 intros H. apply Bool.andb_true_iff in H as [H1 H2].
 pose proof (stack_allocProof.stack_alloc_lab_pres n (stack_alloc.next_lab p 2) p (conj H1 (conj H2 (N.le_refl _)))) as H.
 destruct (stack_alloc.comp n (stack_alloc.next_lab p 2) p) as [cp nl]. cbn [FST] in *.
 destruct H as (H & H' & _). apply Bool.andb_true_iff; auto.
Qed.

Lemma every_initial_map {B : Type} (f : B -> N * prog a) (P : B -> bool) xs :
 (forall x, P x -> initial_prog_labels (f x)) -> EVERY P xs -> EVERY initial_prog_labels (MAP f xs).
Proof.
 intros Hf Hxs. apply EVERY_Forall. apply Forall_map.
 eapply Forall_impl; [exact Hf|]. apply EVERY_Forall; exact Hxs.
Qed.
Lemma initial_labels_pipeline f jump0 off gen mh sp start dc (cd : list (N * prog a)) :
 EVERY initial_prog_labels cd ->
 EVERY initial_prog_labels (stack_names.compile f (stack_remove.compile jump0 off gen mh sp start
    (stack_alloc.compile dc (stack_rawcall.compile cd)))).
Proof.
 intros H.
 assert (HR : EVERY initial_prog_labels (stack_rawcall.compile cd)).
 { unfold stack_rawcall.compile; cbv zeta. eapply every_initial_map; [|exact H].
   intros [n p] Hp. unfold initial_prog_labels in *.
   rewrite (proj2 (stack_rawcallProof.extract_labels_comp _ _)). exact Hp. }
 assert (HA : EVERY initial_prog_labels (stack_alloc.compile dc (stack_rawcall.compile cd))).
 { unfold stack_alloc.compile, stack_alloc.stubs. apply EVERY_Forall; apply Forall_app; split.
   - constructor; [|constructor]. unfold initial_prog_labels; cbn [extract_labels].
     rewrite gc_code_labels_empty. reflexivity.
   - apply EVERY_Forall. eapply every_initial_map; [|exact HR]. intros np Hp. apply initial_prog_labels_alloc, Hp. }
 assert (HM : EVERY initial_prog_labels (stack_remove.compile jump0 off gen mh sp start
    (stack_alloc.compile dc (stack_rawcall.compile cd)))).
 { unfold stack_remove.compile, stack_remove.init_stubs. apply EVERY_Forall; apply Forall_app; split.
   - repeat constructor; unfold initial_prog_labels; cbn [extract_labels stack_remove.halt_inst];
      rewrite ?init_code_labels_empty; reflexivity.
   - apply EVERY_Forall. eapply every_initial_map; [|exact HA]. intros [n p] Hp.
     unfold initial_prog_labels, stack_remove.prog_comp in *.
     rewrite <- stack_removeProof.stack_remove_lab_pres. exact Hp. }
 unfold stack_names.compile. eapply every_initial_map; [|exact HM]. intros [n p] Hp.
 unfold initial_prog_labels, stack_names.prog_comp in *.
 rewrite <- stack_namesProof.stack_names_lab_pres. exact Hp.
Qed.

Lemma map_fst_names f (ps : list (N * prog a)) :
 MAP FST (stack_names.compile f ps) = MAP FST ps.
Proof. unfold stack_names.compile. rewrite map_map. apply map_ext. intros [n p]; reflexivity. Qed.
(*! HOL "cakeml/compiler/backend/proofs/stack_to_labProofScript.sml" "stack_to_lab_compile_lab_pres" *)
Theorem stack_to_lab_compile_lab_pres : forall sc dc mh sp off (ps : list (N * prog a)),
 EVERY (fun n => negb (n =? 0) && negb (n =? 1) && negb (n =? 2) && negb (n =? gc_stub_location)) (MAP FST ps) /\
 EVERY (fun '(n,p) =>
  EVERY (fun '(l1,l2) => (l1 =? n) && negb (l2 =? 0) && negb (l2 =? 1)) (extract_labels p) &&
  ALL_DISTINCT (extract_labels p)) ps /\ ALL_DISTINCT (MAP FST ps) ->
 labels_ok (stack_to_lab.compile sc dc mh sp off ps).
Proof.
 intros sc dc mh sp off ps (HN & HL & HD).
 unfold stack_to_lab.compile. apply prog_to_section_labels_ok. split.
 - apply initial_labels_pipeline; exact HL.
 - rewrite map_fst_names, MAP_FST_compile_compile.
   apply ALL_DISTINCT_NoDup_list. apply ALL_DISTINCT_NoDup_list in HD.
   change (NoDup ([0;1;2;gc_stub_location] ++ MAP FST ps)).
   apply NoDup_app_sep.
   + change (NoDup [0;1;2;4]). repeat constructor; simpl; intuition congruence.
   + exact HD.
   + intros x Hpre Hpost. apply EVERY_Forall in HN. rewrite Forall_forall in HN.
     specialize (HN x Hpost). unfold is_true in HN.
     rewrite !Bool.andb_true_iff, !Bool.negb_true_iff, !N.eqb_neq in HN.
     simpl in Hpre. destruct Hpre as [Hx|[Hx|[Hx|[Hx|[]]]]]; subst x; tauto.
Qed.
(*! HOL "cakeml/compiler/backend/proofs/stack_to_labProofScript.sml" "good_code_def" *)
Definition good_code (sp : N) (code0 : list (N * prog a)) : Prop :=
  ALL_DISTINCT (MAP FST code0) /\
  EVERY (fun '(k, p) => (stack_num_stubs <=? k) && stackProps.alloc_arg p) code0 /\
  EVERY (fun p => call_args p 1 2 3 4 0) (MAP SND code0) /\
  EVERY (fun p => reg_bound p sp) (MAP SND code0) /\
  EVERY (fun '(n, p) =>
    EVERY (fun '(l1, l2) => (l1 =? n) && negb (l2 =? 0) && negb (l2 =? 1)) (extract_labels p) &&
    ALL_DISTINCT (extract_labels p)) code0.

(** Local helpers for the composition of the initialisation correctness proofs. *)
Lemma initial_regs_lookup (s : labSem.state a c ffi_t) (rs : list N) n :
 In n rs -> FLOOKUP (FEMPTY |++ MAP (fun r => (r, read_reg r s)) rs) n = SOME (read_reg n s).
Proof.
 induction rs using List.rev_ind; intros Hin; [contradiction|].
 rewrite map_app, FUPDATE_LIST_APPEND.
 change (FLOOKUP ((FEMPTY |++ MAP (fun r => (r, read_reg r s)) rs) |+ (x, read_reg x s)) n = SOME (read_reg n s)).
 rewrite FLOOKUP_UPDATE. destruct (decide (x = n)) as [->|Hne]; [reflexivity|].
 apply IHrs. apply in_app_or in Hin. destruct Hin as [H|[H|[]]]; [exact H|congruence].
Qed.
Lemma initial_renamed_regs f cd co cd3 co3 save (s : labSem.state a c ffi_t) r :
 BIJ (stack_names.find_name f) UNIV UNIV -> In r [2;3;4] ->
 FLOOKUP (regs (stack_namesProof.make_init f cd co
   (make_init cd3 co3 (MAP (stack_names.find_name f) [2;3;4]) save s))) r =
 SOME (read_reg (stack_names.find_name f r) s).
Proof.
 intros HB Hin.
 unfold stack_namesProof.make_init. cbn [stackSem.set_ffi_save_regs stackSem.set_compile_oracle
  stackSem.set_compile stackSem.set_regs stackSem.set_code stackSem.regs make_init].
 rewrite <- (LINV_DEF (stack_names.find_name f) UNIV UNIV (proj1 HB) r Logic.I) at 1.
 rewrite FLOOKUP_MAP_KEYS_MAPPED by exact (proj1 (BIJ_LINV_BIJ _ _ _ HB)).
 apply initial_regs_lookup. apply in_map, Hin.
Qed.

Lemma memory_assumption_propagates f cd co cd3 co3 save (s : labSem.state a c ffi_t) bm dsp :
 BIJ (stack_names.find_name f) UNIV UNIV -> good_dimindex a -> memory_assumption f bm dsp s ->
 stack_removeProof.propagate_these (stack_namesProof.make_init f cd co
   (make_init cd3 co3 (MAP (stack_names.find_name f) [2;3;4]) save s)) bm dsp.
Proof.
 intros HB Hg (p2 & p3 & p4 & bp & R2 & R3 & R4 & M0 & M1 & M2 & M3 & M4 & Hcb & Hle & Ha2 & Ha4 & Hab & Hlen & Hmem).
 unfold stack_removeProof.propagate_these. split; [exact Hg|]. exists p2,p3,p4,bp.
 split; [rewrite initial_renamed_regs by (assumption || simpl; tauto); rewrite R2; reflexivity|].
 split; [rewrite initial_renamed_regs by (assumption || simpl; tauto); rewrite R3; reflexivity|].
 split; [rewrite initial_renamed_regs by (assumption || simpl; tauto); rewrite R4; reflexivity|].
 cbn [stack_namesProof.make_init make_init stackSem.set_ffi_save_regs stackSem.set_compile_oracle
  stackSem.set_compile stackSem.set_regs stackSem.set_code stackSem.memory stackSem.mdomain stackSem.code_buffer].
 do 2 (split; [assumption|]). split.
 - rewrite M2. f_equal. rewrite <- !WORD_ADD_ASSOC. f_equal. apply WORD_ADD_COMM.
 - repeat split; assumption.
Qed.

Lemma inverse_saved_regs f save sp :
 BIJ (stack_names.find_name f) UNIV UNIV -> 2 <= sp ->
 EVERY (fun r => bool_decide (stack_names.find_name f (r + sp - 2) IN save)) [2;3;4] ->
 (sp INSERT ((sp + 1) INSERT ((sp + 2) INSERT EMPTY))) SUBSET
    IMAGE (LINV (stack_names.find_name f) UNIV) save.
Proof.
 intros HB Hsp Hsave. unfold pred_set.SUBSET. intros x Hx.
 change (x = sp \/ x = sp + 1 \/ x = sp + 2 \/ False) in Hx.
 apply EVERY_Forall in Hsave. inversion Hsave as [|r rs H2 Hrest]; subst.
 inversion Hrest as [|r rs H3 Hrest2]; subst. inversion Hrest2 as [|r rs H4 Hnil]; subst.
 apply bool_decide_spec in H2. apply bool_decide_spec in H3. apply bool_decide_spec in H4.
 exists (stack_names.find_name f x). split.
 - symmetry. exact (LINV_DEF (stack_names.find_name f) UNIV UNIV (proj1 HB) x Logic.I).
 - destruct Hx as [->|[->|[->|[]]]].
   + replace (2 + sp - 2) with sp in H2 by lia; exact H2.
   + replace (3 + sp - 2) with (sp+1) in H3 by lia; exact H3.
   + replace (4 + sp - 2) with (sp+2) in H4 by lia; exact H4.
Qed.

Lemma good_code_names sp (ps : list (N * prog a)) : good_code sp ps ->
 EVERY (fun n => (stack_num_stubs <=? n)) (MAP FST ps).
Proof.
 intros (_ & H & _). apply EVERY_Forall. apply Forall_map. apply EVERY_Forall in H.
 eapply Forall_impl; [|exact H]. intros [n p] Hnp. apply Bool.andb_true_iff in Hnp; exact (proj1 Hnp).
Qed.
Lemma reg_names_combine (ps : list (N * prog a)) sp :
 EVERY (fun p => reg_bound p sp) (MAP SND ps) ->
 EVERY (fun n => (stack_num_stubs <=? n + 1)) (MAP FST ps) ->
 EVERY (fun '(n,p) => reg_bound p sp && (stack_num_stubs <=? n + 1)) ps.
Proof.
 intros HR HN. apply EVERY_Forall in HR. apply EVERY_Forall in HN.
 rewrite Forall_map, Forall_forall in HR,HN. apply EVERY_Forall. rewrite Forall_forall.
 intros [n p] Hp. apply Bool.andb_true_iff. split; [exact (HR (n,p) Hp)|exact (HN (n,p) Hp)].
Qed.
Lemma alloc_comp_reg_bound (dc : data_to_word.config) sp (ps : list (N * prog a)) :
 10 <= sp -> EVERY (fun p => reg_bound p sp) (MAP SND ps) ->
 EVERY (fun p => reg_bound p sp) (MAP SND (MAP stack_alloc.prog_comp ps)).
Proof.
 intros Hsp H. pose proof (stack_allocProof.stack_alloc_reg_bound sp ps dc (conj Hsp H)) as Hreg.
 unfold stack_alloc.compile in Hreg. rewrite map_app in Hreg. apply EVERY_Forall in Hreg. apply Forall_app in Hreg.
 apply EVERY_Forall. exact (proj2 Hreg).
Qed.
Lemma map_fst_alloc (ps : list (N * prog a)) : MAP FST (MAP stack_alloc.prog_comp ps) = MAP FST ps.
Proof. rewrite map_map. apply map_ext. intros [n p]; reflexivity. Qed.
Lemma alloc_code_names dc (ps : list (N * prog a)) :
 MAP FST (stack_alloc.compile dc (stack_rawcall.compile ps)) = gc_stub_location :: MAP FST ps.
Proof.
 unfold stack_alloc.compile, stack_alloc.stubs. rewrite map_app, map_fst_alloc,
 stack_rawcallProof.MAP_FST_compile. reflexivity.
Qed.
Lemma good_code_alloc_pre dc sp (ps : list (N * prog a)) :
 10 <= sp -> good_code sp ps ->
 EVERY (fun '(n,p) => reg_bound p sp && (stack_num_stubs <=? n+1))
  (stack_alloc.compile dc (stack_rawcall.compile ps)).
Proof.
 intros Hsp H. apply reg_names_combine.
 - apply stack_allocProof.stack_alloc_reg_bound. split; [exact Hsp|].
   rewrite stack_rawcallProof.stack_rawcall_reg_bound. exact (proj1 (proj2 (proj2 (proj2 H)))).
 - rewrite alloc_code_names. cbn [EVERY].
   change ((stack_num_stubs <=? gc_stub_location + 1) && EVERY (fun n => stack_num_stubs <=? n+1) (MAP FST ps) = true).
   apply Bool.andb_true_iff; split; [reflexivity|].
   pose proof (good_code_names _ _ H) as Hn. apply EVERY_Forall in Hn.
   apply EVERY_Forall. eapply Forall_impl; [|exact Hn]. intros n Hle. apply N.leb_le in Hle; apply N.leb_le; lia.
Qed.

Lemma good_code_alloc_map_pre (dc : data_to_word.config) sp (ps : list (N * prog a)) :
 10 <= sp -> good_code sp ps ->
 EVERY (fun '(n,p) => reg_bound p sp && (stack_num_stubs <=? n+1)) (MAP stack_alloc.prog_comp ps).
Proof.
 intros Hsp H. apply reg_names_combine.
 - apply (alloc_comp_reg_bound dc); [exact Hsp|exact (proj1 (proj2 (proj2 (proj2 H))))].
 - rewrite map_fst_alloc. pose proof (good_code_names _ _ H) as Hn. apply EVERY_Forall in Hn.
   apply EVERY_Forall. eapply Forall_impl; [|exact Hn]. intros n Hle. apply N.leb_le in Hle; apply N.leb_le; lia.
Qed.

Lemma initialization_discharge f dc jump0 off gen mh sp start (ps : list (N * prog a))
    co cd3 co3 save (t : labSem.state a c ffi_t) :
 good_code sp ps -> (forall n, good_code sp (FST (SND (co n)))) ->
 10 <= sp -> stack_remove.max_stack_alloc <= mh -> BIJ (stack_names.find_name f) UNIV UNIV ->
 EVERY (fun r => bool_decide (stack_names.find_name f (r+sp-2) IN save)) [2;3;4] ->
 let co1 := (I ## (MAP stack_alloc.prog_comp ## I)) ∘ co in
 let co2 := (I ## (MAP (stack_remove.prog_comp jump0 off sp) ## I)) ∘ co1 in
 let cd1 := stack_alloc.compile dc (stack_rawcall.compile ps) in
 let cd2 := stack_remove.compile jump0 off gen mh sp start cd1 in
 stack_removeProof.discharge_these jump0 off gen mh sp start co1 cd1
  (stack_namesProof.make_init f (fromAList cd2) co2
    (make_init cd3 co3 (MAP (stack_names.find_name f) [2;3;4]) save t)).
Proof.
 intros Hcode Hor Hsp Hmh HB Hsave. cbv zeta. unfold stack_removeProof.discharge_these.
 split; [apply good_code_alloc_pre; assumption|]. split.
 - intros n i p Hmem. destruct (co n) as [cfg [pr bm]] eqn:E.
   specialize (Hor n). rewrite E in Hor. cbn [FST SND] in Hor.
   cbn [PAIR_MAP I FST SND fst snd] in Hmem.
   pose proof (good_code_alloc_map_pre dc sp pr Hsp Hor) as H.
   apply EVERY_Forall in H. rewrite Forall_forall in H. unfold is_true in Hmem. rewrite MEM_In in Hmem.
   specialize (H (i,p) Hmem). apply Bool.andb_true_iff in H. split; [exact (proj1 H)|].
   apply N.leb_le; exact (proj2 H).
 - cbn [stack_namesProof.make_init make_init stackSem.set_ffi_save_regs stackSem.set_compile_oracle
    stackSem.set_compile stackSem.set_regs stackSem.set_code stackSem.code stackSem.compile_oracle
    stackSem.ffi_save_regs stackSem.use_stack stackSem.use_store stackSem.use_alloc].
   split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split.
   + apply domain_lookup. eexists. rewrite lookup_fromAList. reflexivity.
   + split; [apply inverse_saved_regs; [exact HB|lia|exact Hsave]|].
     split; [discriminate|]. split; [discriminate|]. split; [discriminate|exact Hmh].
Qed.


Lemma initialized_alloc_bound gen mh bm dsp co jp off sp cd (s si : stackSem.state a c ffi_t) :
 stack_removeProof.make_init_opt gen mh bm dsp co jp off sp cd s = SOME si ->
 LENGTH (bitmaps si) + LENGTH (wordSem.buffer_buffer (data_buffer si)) + wordSem.space_left (data_buffer si) < dimword a - 1.
Proof.
 unfold stack_removeProof.make_init_opt.
 destruct (evaluate _) as [[r|] st] eqn:E; [discriminate|].
 destruct (classical_dec _) as [Hprop|Hprop]; [|discriminate].
 intros Hsi. injection Hsi as <-.
 unfold stack_removeProof.init_prop in Hprop. destruct Hprop as (curr & other & bp & len & Hprop).
 cbn [stack_removeProof.init_reduce bitmaps data_buffer wordSem.buffer_buffer wordSem.space_left] in *.
 assert (Hlen : LENGTH bm + dsp + 1 < dimword a) by tauto.
 change (LENGTH bm + 0 + dsp < dimword a - 1). lia.
Qed.


Lemma good_code_entry sp (ps : list (N * prog a)) : good_code sp ps -> forall n p, In (n,p) ps ->
 n <> gc_stub_location /\ alloc_arg p.
Proof.
 intros (_ & H & _) n p Hin. apply EVERY_Forall in H. rewrite Forall_forall in H.
 specialize (H (n,p) Hin). apply Bool.andb_true_iff in H as [Hn Hp]. split; [|exact Hp].
 apply N.leb_le in Hn. change (5 <= n) in Hn. change (n <> 4). lia.
Qed.
Lemma good_code_rawcall_entry sp (ps : list (N * prog a)) : good_code sp ps ->
 forall k p, ALOOKUP (stack_rawcall.compile ps) k = SOME p -> k <> gc_stub_location /\ alloc_arg p.
Proof.
 intros Hgood k p Hlook. apply ALOOKUP_MEM in Hlook. unfold is_true in Hlook; rewrite MEM_In in Hlook.
 unfold stack_rawcall.compile in Hlook; cbv zeta in Hlook.
 apply in_map_iff in Hlook. destruct Hlook as ([n q] & Eq & Hin).
 injection Eq as En Ep. subst n p.
 rewrite (proj2 (stack_rawcallProof.call_arg_comp _ _)). exact (good_code_entry _ _ Hgood k q Hin).
Qed.


Lemma good_code_label_pres sc dc mh sp off (ps : list (N * prog a)) :
 good_code sp ps -> labels_ok (stack_to_lab.compile sc dc mh sp off ps).
Proof.
 intros H. apply stack_to_lab_compile_lab_pres. split.
 - pose proof (good_code_names _ _ H) as Hn. apply EVERY_Forall in Hn.
   apply EVERY_Forall. eapply Forall_impl; [|exact Hn]. intros n Hle.
   apply N.leb_le in Hle. change (5 <= n) in Hle.
   unfold is_true. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff, !N.eqb_neq.
   unfold gc_stub_location, stack_num_stubs. cbn. lia.
 - split; [exact (proj2 (proj2 (proj2 (proj2 H))))|exact (proj1 H)].
Qed.
Lemma labels_no_stubs f jp off sp (ps : list (N * prog a)) :
 EVERY initial_prog_labels ps ->
 EVERY initial_prog_labels
   (stack_names.compile f (MAP (stack_remove.prog_comp jp off sp) (MAP stack_alloc.prog_comp ps))).
Proof.
 intros H. unfold stack_names.compile. eapply (every_initial_map _ initial_prog_labels _).
 - intros [n p] Hp. unfold initial_prog_labels, stack_names.prog_comp in *.
   rewrite <- stack_namesProof.stack_names_lab_pres; exact Hp.
 - eapply (every_initial_map _ initial_prog_labels _).
   + intros [n p] Hp. unfold initial_prog_labels, stack_remove.prog_comp in *.
     rewrite <- stack_removeProof.stack_remove_lab_pres; exact Hp.
   + eapply (every_initial_map _ initial_prog_labels _); [|exact H].
     intros np Hp. apply initial_prog_labels_alloc, Hp.
Qed.
Lemma call_args_no_stubs f jp off sp (ps : list (N * prog a)) :
 EVERY (fun p => call_args p 1 2 3 4 0) (MAP SND ps) ->
 EVERY (fun p => call_args p (stack_names.find_name f 1) (stack_names.find_name f 2)
   (stack_names.find_name f 3) (stack_names.find_name f 4) (stack_names.find_name f 0))
 (MAP SND (stack_names.compile f (MAP (stack_remove.prog_comp jp off sp) (MAP stack_alloc.prog_comp ps)))).
Proof.
 intros H. apply EVERY_Forall in H. rewrite Forall_map in H.
 unfold stack_names.compile. rewrite !map_map. apply EVERY_Forall. apply Forall_map.
 eapply Forall_impl; [|exact H]. intros [n p] Hp. cbn [SND stack_alloc.prog_comp stack_remove.prog_comp stack_names.prog_comp].
 apply stack_namesProof.call_args_comp. apply stack_removeProof.call_args_comp.
 apply stack_allocProof.comp_call_args. exact Hp.
Qed.
Lemma map_fst_remove jp off sp (ps : list (N * prog a)) :
 MAP FST (MAP (stack_remove.prog_comp jp off sp) ps) = MAP FST ps.
Proof. rewrite map_map. apply map_ext. intros [n p]; reflexivity. Qed.


Lemma oracle_labels_call_args f jp off sp (ps : list (N * prog a)) : good_code sp ps ->
 let qs := stack_names.compile f (MAP (stack_remove.prog_comp jp off sp) (MAP stack_alloc.prog_comp ps)) in
 EVERY (fun '(n,p) =>
   call_args p (stack_names.find_name f 1) (stack_names.find_name f 2) (stack_names.find_name f 3)
     (stack_names.find_name f 4) (stack_names.find_name f 0) &&
   EVERY (fun '(l1,l2) => (l1 =? n) && negb (l2 =? 0) && negb (l2 =? 1)) (extract_labels p) &&
   ALL_DISTINCT (extract_labels p)) qs /\ ALL_DISTINCT (MAP FST qs).
Proof.
 intros Hgood; cbv zeta. split.
 - pose proof (call_args_no_stubs f jp off sp ps (proj1 (proj2 (proj2 Hgood)))) as Hca.
   pose proof (labels_no_stubs f jp off sp ps (proj2 (proj2 (proj2 (proj2 Hgood))))) as HL.
   apply EVERY_Forall in Hca. rewrite Forall_map, Forall_forall in Hca.
   apply EVERY_Forall in HL. rewrite Forall_forall in HL.
   apply EVERY_Forall. rewrite Forall_forall. intros [n p] Hin.
   specialize (Hca (n,p) Hin). specialize (HL (n,p) Hin).
   unfold initial_prog_labels in HL. apply Bool.andb_true_iff in HL as [HL HD].
   apply Bool.andb_true_iff. split; [apply Bool.andb_true_iff; split; assumption|exact HD].
 - rewrite map_fst_names, map_fst_remove, map_fst_alloc. exact (proj1 Hgood).
Qed.

End Initialization.
