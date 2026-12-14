(** Finite clocks through pan_globals, adapted from the pinned Galette proofs by early.py. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.num.extra_theories Require Import bit.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.pancake Require Import panLang pan_globals.
From Galette.cakeml.pancake.semantics Require Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
From Galette.cakeml.pancake.proofs Require Import pan_globalsProof.
From Candidate Require Import Ending InitGlobals.
Open Scope hol_string_scope.
Section Operational.
Context {a : N} {ffi_t : Type}.
Implicit Types s t : state a ffi_t.
Theorem globalize_clock :
  forall (s t : state a ffi_t) start (code0 : list (decl a)) mgs free_addrs tmem tlocals k o ev,
  is_true (ALL_DISTINCT (MAP FST (functions code0))) /\
  t = set_locals tlocals (set_memory tmem (set_memaddrs (memaddrs s UNION free_addrs)
        (set_top_addr (top_addr s + mgs)%w s))) /\
  code s = FEMPTY /\
  globals s = FEMPTY /\
  is_true (byte_aligned (top_addr s)) /\
  good_dimindex a /\
  mgs = (bytes_in_word * n2w (SUM (MAP size_of_shape (dec_shapes code0))))%w /\
  free_addrs = addresses (top_addr s) (SUM (MAP size_of_shape (dec_shapes code0))) /\
  DISJOINT (memaddrs s) free_addrs /\
  (forall addr', addr' IN memaddrs s -> memory s addr' = tmem addr') /\
  (top_addr s + mgs)%w NOTIN memaddrs s /\
  w2n (bytes_in_word : word a) * SUM (MAP size_of_shape (dec_shapes code0)) < dimword a /\
  is_true (EVERY (fun d => is_function d || is_decl d || is_exn_decl d) code0) /\
  semantics_decls s start code0 <> Fail ->
  launched s start code0 k o ev -> launched t start (compile_top code0 start) (SUC k) o ev.
Proof.
  intros s t start code0 mgs free_addrs tmem tlocals k o ev
    (Hd & Ht & Hcode & Hglob & Hal & Hg & Hmgs & Hfree & Hdis & Hmem & Hnot & Hbnd & He & Hsem).
  remember (SUM (MAP size_of_shape (dec_shapes code0))) as N0 eqn:HN0.
  (* the main function *)
  destruct (semantics_decls_has_main' s start code0 Hsem) as (body & rshape & Hmain).
  rewrite Hcode, FLOOKUP_FUPDATE_LIST_ALOOKUP in Hmain by exact Hd.
  destruct (ALOOKUP (functions code0) start) as [x|] eqn:EA; [|discriminate]. injection Hmain as ->.
  assert (Hst' : ~ In (new_main_name code0) (MAP FST (functions code0))).
  { intros Hin. apply (new_main_name_correct code0). apply MEM_is_true_In. exact Hin. }
  (* the source declarations *)
  unfold semantics_decls in Hsem; unfold launched.
  rewrite (decs_stcnames_only_functions [] code0 He) in Hsem |- *.
  assert (Hfe : is_true (EVERY (fun d => is_function d || is_decl d || is_exn_decl d) (compile_top code0 start))).
  { apply (EVERY_mono (fun d => is_function d || is_exn_decl d)); [|apply compile_top_only_functions_or_exns].
    intros [] Hx; cbn in *; congruence. }
  rewrite (decs_stcnames_only_functions [] _ Hfe).
  destruct (evaluate_decls (set_structs [] s) code0) as [s1|] eqn:Es; [|contradiction Hsem; reflexivity].
  cbn beta iota in Hsem.
  subst t mgs free_addrs.
  set (ctxt0 := {| pan_globals.globals := FEMPTY; globals_size := n2w 0;
                   max_globals_size := (bytes_in_word * n2w N0)%w |} : context a).
  destruct (compile_decs ctxt0 (fperm_decs start (new_main_name code0) (resort_decls code0)))
    as [ndecls [nfuns [nexns nctxt]]] eqn:Ec.
  set (L := MAP (fun '(x, (y, (z, w))) => (x, (y, (compile nctxt z, w))))
                (functions (fperm_decs start (new_main_name code0) code0))).
  assert (Hfun : functions (compile_top code0 start) =
     (start, ([], (Seq (nested_seq ndecls) (TailCall (new_main_name code0) []), rshape))) :: L).
  { unfold compile_top. rewrite EA. cbn zeta. rewrite dec_shapes_fperm_decs, dec_shapes_resort_decls_def, <- HN0.
    fold ctxt0. rewrite Ec. rewrite functions_append.
    rewrite (functions_exns nexns) by (rewrite (compile_decs_exns_are_exns _ _ _ _ _ _ Ec); apply EVERY_FILTER_self).
    cbn [app functions name params panLang.body fun_decl_return MAP List.map]. f_equal.
    apply (compile_top_funs _ _ _ _ _ _ _ _ Ec). }
  pose proof (evaluate_decls_exns_wf _ _ _ Es) as (D & F & W).
  rewrite evaluate_decls_only_functions_and_exns_SOME.
  2: { rewrite (exceptions_compile_top code0 start _ EA).
       split; [apply compile_top_only_functions_or_exns|].
       split; [exact (compile_top_shape_wf (set_structs [] s) code0 s1 start (conj Es He))|].
       split; [exact D|split; [|exact W]].
       apply EVERY_In. intros [eid sh] Hin. apply bool_decide_spec.
       pose proof (proj1 (EVERY_In _ _) F _ Hin) as X. cbn in X. apply bool_decide_spec in X. exact X. }
  cbn beta iota.
  set (T1 := set_eshapes _ _).
  (* the source declarations, in resorted order *)
  rewrite <- (resort_decls_evaluate (set_structs [] s) code0 He) in Es.
  unfold resort_decls in Es. rewrite (FILTER_is_name_nil _ He) in Es. cbn [app] in Es.
  rewrite !evaluate_decls_append in Es.
  destruct (evaluate_decls (set_structs [] s) (FILTER is_exn_decl code0)) as [S1|] eqn:E1;
    cbn beta iota in Es; [|discriminate].
  rewrite evaluate_decls_append in Es.
  destruct (evaluate_decls S1 (FILTER is_decl code0)) as [S2|] eqn:E2; cbn beta iota in Es; [|discriminate].
  pose proof (evaluate_decls_only_exn_decls _ _ _ (conj (EVERY_FILTER_self _ _) E1)) as HS1.
  pose proof (evaluate_decls_only_functions _ _ _ (conj (EVERY_FILTER_self _ _) Es)) as Hs1.
  pose proof (evaluate_decls_functions _ _ _ E2) as Hc2. rewrite functions_FILTER' in Hc2.
  pose proof (compile_decs_FILTER_decs _ _ _ _ _ _ Ec) as EcD.
  rewrite FILTER_is_decl_fperm, FILTER_is_decl_resort in EcD.
  pose proof (w2n_bw Hg) as Hbw.
  assert (HsrI : state_rel false ctxt0 S1 (set_locals FEMPTY T1)).
  { rewrite HS1. unfold state_rel, T1, ctxt0.
    cbn [locals globals structs code eshapes memory memaddrs sh_memaddrs clock be ffi base_addr top_addr
         set_locals set_memory set_memaddrs set_top_addr set_eshapes set_code set_structs
         pan_globals.globals max_globals_size].
    split; [word_ring|]. split; [intros C; discriminate C|].
    split; [reflexivity|split; [reflexivity|]].
    split; [rewrite (exceptions_compile_top code0 start _ EA), (proj1 (proj2 (proj2 (exceptions_FILTER_is_function _))));
            reflexivity|].
    split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
    split; [intros v0 val Hv; rewrite Hglob in Hv; discriminate|].
    split; [apply FEVERY_FEMPTY|].
    split; [intros x Hx; apply IN_UNION; left; exact Hx|].
    split; [reflexivity|]. split; [exact Hmem|]. split; [reflexivity|].
    split; [intros f vs p r Hf; rewrite Hcode in Hf; discriminate|].
    split; [intros v1 v2 sh1 a1 sh2 a2 (_ & Hq1 & _); rewrite Hglob in Hq1; discriminate|].
    split.
    - intros Hin. apply IN_UNION in Hin as [Hin|Hin]; [exact (Hnot Hin)|].
      apply in_addresses in Hin as (i & Hi & Hlt).
      assert (E : ((n2w N0 : word a) * bytes_in_word)%w = (n2w i * bytes_in_word)%w).
      { apply (proj1 (WORD_EQ_ADD_LCANCEL (top_addr s) _ _)). rewrite <- Hi. word_ring. }
      apply n2w_mul_bw_inj in E; [lia|exact Hg| |].
      + rewrite <- Hbw, N.mul_comm. exact Hbnd.
      + apply (N.le_lt_trans _ (N0 * (dimindex a / 8))); [apply N.mul_le_mono_r; lia|].
        rewrite <- Hbw, N.mul_comm. exact Hbnd.
    - split; [apply byte_aligned_add; split; [exact Hal|apply byte_aligned_bytes_in_word_mul, Hg]|exact Hg]. }
  assert (HD0 : SUM (MAP size_of_shape (dec_shapes (FILTER is_decl code0))) = N0)
    by (rewrite (proj1 (proj2 (proj2 (dec_shapes_FILTER code0)))); exact (eq_sym HN0)).
  destruct (evaluate_decls_init_globals_lemma S1 (FILTER is_decl code0) S2 ndecls [] [] nctxt ctxt0
              (set_locals FEMPTY T1) (addresses (top_addr s) N0)) as (t2 & Et2 & Hr2 & Hck2 & Hff2 & Hlc2 & Hal2).
  { split; [exact E2|]. split; [apply EVERY_FILTER_self|]. split; [exact EcD|]. split; [exact HsrI|].
    rewrite HD0. split.
    { f_equal. unfold T1, ctxt0. cbn [top_addr set_locals set_memory set_memaddrs set_top_addr set_eshapes set_code
        set_structs globals_size]. word_ring. }
    split; [rewrite HS1; exact Hdis|].
    split; [intros x Hx; apply IN_UNION; right; exact Hx|].
    split; [apply (proj1 aligned_0)|].
    split; [rewrite HS1; exact Hcode|].
    split; [intros v0 sh addr' (Hq & _); rewrite HS1 in Hq; cbn [globals set_eshapes set_structs] in Hq;
            rewrite Hglob in Hq; discriminate|].
    exact Hbnd. }
  set (start' := new_main_name code0) in *.
  set (M := functions (fperm_decs start start' code0)) in *.
  assert (HdM : is_true (ALL_DISTINCT (MAP FST M))) by (apply ALL_DISTINCT_fperm_decs, Hd).
  assert (HdL : is_true (ALL_DISTINCT (MAP FST L))) by (unfold L; rewrite MAP_FST_compile_fn; exact HdM).
  assert (HnM : ALOOKUP M start = NONE).
  { apply ALOOKUP_NONE. intros Hm. apply MEM_is_true_In in Hm. unfold M in Hm.
    rewrite MAP_FST_functions_fperm in Hm. apply in_map_iff in Hm as (n & Hn & Hin).
    assert (n = start') by (rewrite <- (fperm_name_cancel start start' n), Hn; apply fperm_name_self).
    subst n. exact (Hst' Hin). }
  assert (HnL : ALOOKUP L start = NONE) by (unfold L; rewrite ALOOKUP_MAP4; cbn; rewrite HnM; reflexivity).
  assert (HM' : ALOOKUP M start' = SOME ([], (fperm start start' body, rshape))).
  { unfold M. rewrite <- (fperm_name_self start start') at 2. rewrite ALOOKUP_fperm, EA. reflexivity. }
  assert (HL' : ALOOKUP L start' = SOME ([], (compile nctxt (fperm start start' body), rshape)))
    by (unfold L; rewrite ALOOKUP_MAP4; cbn beta; rewrite HM'; reflexivity).
  assert (HcT1 : code T1 = (FEMPTY |+ (start, ([], (Seq (nested_seq ndecls) (TailCall start' []), rshape)))) |++ L).
  { unfold T1. cbn [code set_eshapes set_code set_structs set_locals set_memory set_memaddrs set_top_addr].
    rewrite Hcode, Hfun. reflexivity. }
  assert (Hinit : done_at t2 start' k o ev -> done_at T1 start (SUC k) o ev).
  { apply (init_clock T1 t2 start start' (nested_seq ndecls) rshape [] (compile nctxt (fperm start start' body))).
    split; [rewrite HcT1, FLOOKUP_FUPDATE_LIST_ALOOKUP, HnL by exact HdL; apply FLOOKUP_UPDATE_SAME_|].
    split; [rewrite HcT1, FLOOKUP_FUPDATE_LIST_ALOOKUP, HL' by exact HdL; reflexivity|].
    split; [exact Et2|]. split; [exact Hck2|]. rewrite Hff2. reflexivity. }
  intro Run. apply Hinit.
  pose proof (renamed s1 start start' start k o ev Run) as Hsf. rewrite fperm_name_self in Hsf.
  set (C := fperm_code start start' (code s1)) in Hsf.
  assert (HC : C = FEMPTY |++ M).
  { unfold C, M. rewrite Hs1. cbn [code set_code]. rewrite Hc2, HS1. cbn [code set_eshapes set_structs].
    rewrite Hcode, ?FUPDATE_LIST_nil_, functions_FILTER, fperm_code_FUPDATE_LIST_functions. cbn [FUPDATE_LIST FOLDL]. rewrite fperm_code_FEMPTY.
    reflexivity. }
  apply (global_state nctxt (set_locals FEMPTY (set_code C s1))).
  - assert (HCrel : forall f vs p r, FLOOKUP C f = SOME (vs, (p, r)) ->
                      FLOOKUP (code t2) f = SOME (vs, (compile nctxt p, r))).
    { intros f vs p r Hf. rewrite HC, FLOOKUP_FUPDATE_LIST_ALOOKUP in Hf by exact HdM.
      destruct (ALOOKUP M f) as [y|] eqn:EM; [injection Hf as ->|discriminate].
      pose proof (evaluate_invariants _ _ _ _ Et2) as (_ & _ & _ & _ & _ & _ & Hct & _).
      rewrite Hct. change (code (set_locals FEMPTY T1)) with (code T1).
      rewrite HcT1, FLOOKUP_FUPDATE_LIST_ALOOKUP by exact HdL.
      unfold L. rewrite ALOOKUP_MAP4. cbn beta. fold M. rewrite EM. reflexivity. }
    pose proof (sr_code_locals false nctxt S2 t2 C Hr2 HCrel) as G.
    rewrite Hlc2 in G. rewrite Hs1. exact G.
  - apply reset_locals. exact Hsf.
Qed.

End Operational.
