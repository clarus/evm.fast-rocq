(** Quantitative adaptation of Galette crep_to_loopProof. See bank.py and crep.py. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte bitstring.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist sptree.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
Import wordLang(word_loc(..)).
From Galette.cakeml.pancake Require Import pan_common crepLang loopLang crep_to_loop.
From Galette.cakeml.pancake.semantics Require panSem crepSem crepProps.
From Galette.cakeml.pancake.semantics Require Import pan_commonProps loopSem loopProps.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof.
Open Scope N_scope.

From Galette.cakeml.pancake.proofs Require Import crep_to_loopProof.
From Candidate Require Import CrepWeight BankWeight CrepExpr BankLeaf.
Section NCompile.
Context {a : N} {ffi_t : Type}.
Implicit Types (s : crepSem.state a ffi_t) (t : loopSem.state a ffi_t).

Lemma tick_price m v : v <> 0 ->
 (N.max 35 m+1)*v = (N.max 35 m+1)*(v-1)+(N.max 35 m+1).
Proof.
 intro H. rewrite <- (N.mul_1_r (N.max 35 m+1)) at 3.
 rewrite <- N.mul_add_distr_l. f_equal. lia.
Qed.
Ltac crep_step H := rewrite crep_unfold in H; cbn [crepSem.evaluate_body] in H;
  unfold crepSem.fcl in H; rewrite ?crepSem.fix_clock_evaluate in H; cbn beta in H.

Lemma priced_args (s : crepSem.state a ffi_t) (t : loopSem.state a ffi_t) ctxt l (argexps : list (crepLang.exp a)) args p les tmp nl :
  rels s t ctxt l -> OPT_MMAP (crepSem.eval s) argexps = SOME args ->
  compile_exps ctxt (vmax ctxt + 1) l argexps = (p, (les, (tmp, nl))) ->
  exists ck st2, ck = countList argexps /\
    (forall extra, evaluate (nested_seq (p ++ MAP2 Assign (gen_temps tmp (LENGTH les)) les),
                             set_clock (clock t + (ck + extra)) t) =
                   (NONE, set_clock (clock st2 + extra) st2)) /\
    get_vars (gen_temps tmp (LENGTH les)) st2 = SOME (MAP wlab_wloc args) /\
    state_rel s st2 /\ mem_rel (crepSem.memory s) (memory st2) (crepSem.memaddrs s) /\
    globals_rel (crepSem.globals s) (globals st2) /\ code_rel ctxt (crepSem.code s) (code st2) /\
    locals_rel ctxt l (crepSem.locals s) (locals st2) /\ LENGTH les = LENGTH argexps.
Proof.
  intros Hr Ees C.
  destruct Hr as (R1 & R2 & R3 & R4 & R5).
  assert (Hv : vmax ctxt < vmax ctxt + 1) by lia.
  destruct (priced_comp_exps_preserves_eval argexps s args t ctxt (vmax ctxt + 1) l p les tmp nl
              (conj Ees (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj C Hv))))))))
    as (ck & st & rateck & E & Hles & S1 & S2 & S3 & S4 & S5).
  destruct (compile_exps_out_rel _ _ _ _ _ _ _ _ C) as (Ok & Le & El & Len).
  set (ntmps := gen_temps tmp (LENGTH les)).
  assert (Hlen : LENGTH ntmps = LENGTH les) by (unfold ntmps, gen_temps; apply LENGTH_GENLIST_c).
  assert (Hdist : ALL_DISTINCT ntmps).
  { unfold ntmps, gen_temps. apply ALL_DISTINCT_GENLIST. intros m1 m2 (_ & _ & Hm). lia. }
  assert (Hlenws : LENGTH les = LENGTH (MAP wlab_wloc args)).
  { rewrite (opt_mmap_length_eq _ _ _ Hles). reflexivity. }
  assert (Hdl : distinct_lists ntmps (FLAT (MAP locals_touched les))).
  { apply distinct_lists_iff. intros x Hx Hx'.
    unfold ntmps, gen_temps in Hx. apply In_GENLIST_iff in Hx as (i & _ & ->).
    pose proof (proj1 (proj2 R5)) as Hmax.
    refine (_ (compile_exps_le_tmp_domain ctxt (vmax ctxt + 1) l argexps p les tmp nl (tmp + i)
                 (conj Hmax (conj C (conj Hv (conj _ (proj2 (MEM_In _ _) Hx'))))))).
    - intros [Hlt _]. lia.
    - intros k Hk. apply (var_hyp_of_evals s t ctxt l argexps args); [|exact Ees|apply MEM_In, Hk].
      exact (conj R1 (conj R2 (conj R3 (conj R4 R5)))). }
  apply opt_mmap_eq_some in Hles.
  rewrite El in S5. pose proof (locals_back ctxt l _ _ _ p R5 Ok S5) as Hl'.
  exists ck, (set_locals (alist_insert ntmps (MAP wlab_wloc args) (locals st)) st). split; [exact rateck|].
  split; [|split; [|split; [exact S1|split; [exact S2|split; [exact S3|split; [exact S4|split]]]]]].
  - intros extra.
    assert (Hnt : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
    rewrite (ev_nested_app _ _ _ _ (ev_add1 _ _ _ _ _ E Hnt extra)).
    assert (Hles' : MAP (eval (set_clock (clock st + extra) st)) les = MAP SOME (MAP wlab_wloc args))
      by (rewrite eval_set_clock; exact Hles).
    rewrite (loop_eval_nested_assign_distinct_eq les ntmps _ (MAP wlab_wloc args)
               (conj Hles' (conj Hdl (conj Hdist Hlen)))).
    f_equal; apply loop_state_ext; reflexivity.
  - apply get_vars_local_update_some_eq. split; [exact Hdist|rewrite Hlen; exact Hlenws].
  - cbn [set_locals locals]. destruct Hl' as (Hd & Hm & Hs & Hl). split; [exact Hd|].
    split; [exact Hm|]. split.
    + intros k Hk. unfold pred_set.IN in *. rewrite domain_lookup, lookup_alist_insert_any.
      destruct (ALOOKUP _ k); [eexists; reflexivity|apply domain_lookup, Hs, Hk].
    + intros vn x Hx. destruct (Hl vn x Hx) as (n & Hn & Hnd & Hlk). exists n.
      split; [exact Hn|]. split; [exact Hnd|].
      rewrite lookup_alist_insert_any.
      destruct (ALOOKUP (ZIP (ntmps, MAP wlab_wloc args)) n) eqn:Ea; [|exact Hlk].
      exfalso. apply ALOOKUP_In in Ea.
      assert (Hin : In n ntmps).
      { clear - Ea. revert Ea; generalize (MAP wlab_wloc args); induction ntmps as [|y ys IHy];
          intros [|z zs] Ea; cbn in Ea; try contradiction.
        destruct Ea as [Ea|Ea]; [injection Ea as -> _; left; reflexivity|right; eapply IHy; eauto]. } unfold ntmps, gen_temps in Hin. apply In_GENLIST_iff in Hin as (i & _ & ->).
      specialize (Hm _ _ Hn). lia.
  - exact Len.
Qed.

(*! HOL "cakeml/pancake/proofs/crep_to_loopProofScript.sml" "all_distinct_ctxt_lookup_all_distinct" *)
Theorem all_distinct_ctxt_lookup_all_distinct : forall (rts : list N) ctxt n,
  ALL_DISTINCT rts /\ distinct_vars (vars ctxt) ->
  ALL_DISTINCT (rt_vars (vars ctxt) rts n).
Proof.
  intros rts ctxt mx [Hr Hd]. unfold is_true in *. unfold rt_vars.
  destruct (OPT_MMAP (FLOOKUP (vars ctxt)) rts) as [m|] eqn:E; [|reflexivity].
  revert m E Hr; induction rts as [|r rs IH]; intros m E Hr; [injection E as <-; reflexivity|].
  cbn [ALL_DISTINCT] in Hr. apply andb_prop in Hr as [H1 H2].
  cbn [OPT_MMAP OPTION_BIND] in E.
  destruct (FLOOKUP (vars ctxt) r) as [n|] eqn:Er; [|discriminate]. cbn [OPTION_BIND] in E.
  destruct (OPT_MMAP (FLOOKUP (vars ctxt)) rs) as [ms|] eqn:Ers; [|discriminate].
  injection E as <-. cbn [ALL_DISTINCT]. rewrite (IH ms eq_refl H2), Bool.andb_true_r.
  destruct (MEM n ms) eqn:Em; [|reflexivity]. exfalso. apply MEM_In in Em.
  destruct (OPT_MMAP_In_res _ _ _ _ Ers Em) as (r' & Hr' & Hf).
  pose proof (Hd r r' n n (conj Er (conj Hf eq_refl))) as <-.
  apply MEM_In in Hr'. rewrite Hr' in H1. discriminate.
Qed.

Lemma priced_nc_Call s caltyp fname argexps :
  (forall p' s', crepSem.eval_lt (p', s') (crepLang.Call caltyp fname argexps, s) -> priced_nc_P p' s') ->
  priced_nc_P (crepLang.Call caltyp fname argexps) s.
Proof.
  intros IH res s1 t ctxt l H Hne Hr. pose proof (crepSem.evaluate_clock _ _ _ _ H) as Fuel. crep_step H.
  destruct (OPT_MMAP (crepSem.eval s) argexps) as [args|] eqn:Ea;
    [|injection H as <- _; congruence].
  destruct (crepSem.lookup_code (crepSem.code s) fname args (LENGTH args))
    as [[prog0 newlocals]|] eqn:Elc; [|injection H as <- _; congruence].
  unfold crepSem.lookup_code in Elc.
  destruct (FLOOKUP (crepSem.code s) fname) as [[ns prog]|] eqn:Ecode; [|discriminate].
  destruct (LENGTH ns =? LENGTH args) eqn:Elen; [|discriminate].
  destruct (ALL_DISTINCT ns) eqn:Edn; [|discriminate].
  cbn [andb] in Elc. injection Elc as <- <-.
  cbv beta iota in H. rewrite ?crepSem.fix_clock_evaluate in H.
  destruct (match caltyp with NONE => false | SOME (rts, _) => negb (ALL_DISTINCT rts) end)
    eqn:Ert; [injection H as <- _; congruence|].
  pose proof Hr as Hr0. destruct Hr as (R1 & R2 & R3 & R4 & R5).
  destruct (proj2 R4 fname ns prog Ecode) as (loc & len & Hf & Hlen & _).
  apply N.eqb_eq in Elen.
  cbn [compile].
  destruct (compile_exps ctxt (vmax ctxt + 1) l argexps) as [p [les [tmp nl]]] eqn:C.
  destruct (priced_args s t ctxt l argexps args p les tmp nl Hr0 Ea C)
    as (ck1 & st2 & rateck1 & Eargs & Hgv & S1 & S2 & S3 & S4 & S5 & Hlles).
  assert (Hdest : find_lab ctxt fname = loc) by (unfold find_lab; rewrite Hf; reflexivity).
  rewrite Hdest.
  set (lns := GENLIST I len) in *.
  set (nargs := gen_temps tmp (LENGTH les)) in *.
  set (env := fromAList (ZIP (lns, MAP wlab_wloc args))).
  set (nctxt := ctxt_fc (target ctxt) (funcs ctxt) ns lns).
  set (body := ocompile nctxt (list_to_num_set lns) prog).
  assert (Hlns : LENGTH lns = len) by (unfold lns; apply LENGTH_GENLIST_c).
  assert (Hcode2 : lookup loc (code st2) = SOME (lns, body)).
  { destruct (proj2 S4 fname ns prog Ecode) as (loc' & len' & Hf' & Hlen' & Hlook').
    rewrite Hf in Hf'. injection Hf' as <- <-. exact Hlook'. }
  assert (Hfind : forall k, find_code (SOME loc) (MAP wlab_wloc args) (code (set_clock k st2)) =
                            SOME (env, body)).
  { intros k. cbn [find_code code set_clock]. rewrite Hcode2.
    replace (LENGTH (MAP wlab_wloc args) =? LENGTH lns) with true; [reflexivity|].
    symmetry; apply N.eqb_eq. rewrite Hlns, <- Hlen, Elen, !LENGTH_length, length_map.
    reflexivity. }
  assert (Hgv' : forall k, get_vars nargs (set_clock k st2) = SOME (MAP wlab_wloc args))
    by (intros k; rewrite get_vars_set_clock; exact Hgv).
  assert (Hk : crepSem.clock s = clock st2) by apply S1.
  assert (Hsub : domain l SUBSET domain (locals st2)) by apply S5.
  assert (Hseq : forall extra rt1 rt2,
             evaluate (nested_seq (p ++ MAP2 Assign nargs les ++ [Call rt1 (SOME loc) nargs rt2]),
                       set_clock (clock t + (ck1 + extra)) t) =
             let '(r, s0) := evaluate (Call rt1 (SOME loc) nargs rt2, set_clock (clock st2 + extra) st2) in
             match r with NONE => evaluate (Skip, s0) | _ => (r, s0) end).
  { intros extra rt1 rt2. rewrite app_assoc, (ev_nested_app _ _ _ _ (Eargs extra)).
    cbn [nested_seq]. apply ev_Seq. }
  assert (Hrd : forall rts, ALL_DISTINCT rts = true ->
                ALL_DISTINCT (rt_vars (vars ctxt) rts (vmax ctxt + 1)) = true)
    by (intros rts Hrts; apply all_distinct_ctxt_lookup_all_distinct; split; [exact Hrts|apply R5]).
  destruct (crepSem.clock s =? 0) eqn:Eck.
  { (* time out *)
    injection H as <- <-. apply N.eqb_eq in Eck.
    destruct caltyp as [[rts hdl]|].
    - cbn [negb] in Ert. apply Bool.negb_false_iff in Ert.
      exists ck1, (SOME TimeOut), (set_locals LN (set_locals (inter (locals st2) l) st2)). split; [apply unchanged; [assumption|intro; cbn [resume need];lia]|]. split.
      + replace ck1 with (ck1 + 0) by lia. cbv beta iota zeta. rewrite Hseq.
        unfold_eval. rewrite Hgv', Hfind. cbv beta iota. rewrite (Hrd rts Ert). cbn [negb].
        cbn [cut_res IS_SOME]. unfold cut_state. cbn [locals set_clock].
        destruct (classical_dec _) as [_|Hn]; [|contradiction].
        match goal with |- context [(clock ?x =? 0)] =>
          replace (clock x =? 0) with true
            by (symmetry; apply N.eqb_eq; cbn [clock set_clock set_locals]; lia) end.
        cbv beta iota. f_equal. apply loop_state_ext; loop_cbn; try reflexivity. lia.
      + split; [srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
        split; reflexivity.
    - exists ck1, (SOME TimeOut), (set_locals LN st2). split; [apply unchanged; [assumption|intro; cbn [resume need];lia]|]. split.
      + replace ck1 with (ck1 + 0) by lia. cbv beta iota zeta. rewrite Hseq.
        unfold_eval. rewrite Hgv', Hfind. cbv beta iota. cbn [IS_SOME].
        match goal with |- context [(clock ?x =? 0)] =>
          replace (clock x =? 0) with true
            by (symmetry; apply N.eqb_eq; cbn [clock set_clock set_locals]; lia) end.
        cbv beta iota. f_equal. apply loop_state_ext; loop_cbn; try reflexivity. lia.
      + split; [srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
        split; reflexivity. }
  apply N.eqb_neq in Eck.
  match type of H with context [crepSem.evaluate (prog, ?sb0)] =>
    destruct (crepSem.evaluate (prog, sb0)) as [rb stb] eqn:Eb; set (sb := sb0) in * end.
  set (tb := set_clock (clock st2 - 1) (set_locals env st2)).
  assert (Hrb : rels sb tb nctxt (list_to_num_set lns)).
  { assert (Hdl : ALL_DISTINCT lns = true).
    { unfold lns. apply ALL_DISTINCT_GENLIST. intros m1 m2 (_ & _ & Hm). exact Hm. }
    assert (Hm : MAP (crepSem.eval s) argexps = MAP SOME args) by (apply opt_mmap_eq_some; exact Ea).
    assert (Hf' : FLOOKUP (funcs ctxt) fname = SOME (loc, LENGTH lns)) by (rewrite Hlns; exact Hf).
    assert (HL1 : LENGTH ns = LENGTH lns) by lia.
    assert (HL2 : LENGTH args = LENGTH lns) by lia.
    destruct (call_preserve_state_code_locals_rel ns lns args s st2 ctxt l fname argexps prog loc
                (conj Edn (conj Hdl (conj HL1 (conj HL2
                  (conj S1 (conj S2 (conj S3 (conj S4 (conj S5 (conj Ecode (conj Hf' Hm))))))))))))
      as (C1 & C2 & C3).
    split; [exact C1|]. split; [exact S2|]. split; [exact S3|]. split; [exact C2|exact C3]. }
  assert (Hrbne : rb <> SOME crepSem.Error).
  { intros ->. cbv beta iota in H. injection H as <- _. congruence. }
  destruct (IH prog sb ltac:(unfold sb; crepProps.lt_tac) rb stb tb nctxt (list_to_num_set lns)
              Eb Hrbne Hrb) as (ck2 & q & t1 & billck2 & T & Q1 & Q2 & Q3 & Q4 & Eq & P).
  assert (Hq : forall j, q <> NONE -> (forall n, q <> SOME (Break n)) ->
                 (forall n, q <> SOME (Continue n)) -> q <> SOME TimeOut ->
                 evaluate (body, set_clock (clock st2 - 1 + (ck2 + j)) (set_locals env st2)) =
                 (q, set_clock (clock t1 + j) t1)).
  { intros j H1 H2 H3 H4.
    pose proof (ev_add1 _ _ _ _ _ T H4 j) as T'.
    unfold body, ocompile. cbv beta.
    apply loop_liveProof.optimise_correct.
    split; [exact T'|]. split; [subst q; destruct rb as [[]|]; cbn; congruence|].
    split; [exact H2|]. split; [exact H3|exact H1]. }
  assert (Hq0 : q <> NONE -> (forall n, q <> SOME (Break n)) -> (forall n, q <> SOME (Continue n)) ->
                evaluate (body, set_clock (clock st2 - 1 + ck2) (set_locals env st2)) = (q, t1)).
  { intros H1 H2 H3. unfold body, ocompile. cbv beta.
    apply loop_liveProof.optimise_correct.
    split; [exact T|]. split; [subst q; destruct rb as [[]|]; cbn; congruence|].
    split; [exact H2|]. split; [exact H3|exact H1]. }
  destruct rb as [[ | | k | k | retvs | eid | f]|]; cbv beta iota in H; subst q.
  - congruence.
  - (* TimeOut *)
    injection H as <- <-. exists (ck1 + ck2), (SOME TimeOut), t1. split.
       { intros M K A Z. pose proof (tick_price M (crepSem.clock s) Eck) as coef. pose proof (Z _ _ _ Ecode) as Bound. unfold covered in Bound. destruct Bound as [BC BC2].
         specialize (billck2 M 0 ltac:(lia) Z).
         cbn [resume crepSem.clock crepSem.set_locals crepSem.dec_clock crepSem.set_clock sb] in billck2.
         cbn [resume need crepSem.clock crepSem.set_locals crepSem.empty_locals crepSem.set_var];
         try (destruct caltyp as [[rts0 [[id ph0]|]]|]);try (destruct hdl as [[id ph0]|]);lia. } split.
    + destruct caltyp as [[rts hdl]|]; cbv beta iota zeta; rewrite Hseq.
      * cbn [negb] in Ert. apply Bool.negb_false_iff in Ert.
        rewrite (ev_Call_Some_tail loc nargs _ l st2 ck2 _ env body _ _ (Hgv' _) (Hfind _)
                   ltac:(lia) (Hrd rts Ert) Hsub).
        rewrite Hq0 by (try discriminate; intros ?n; discriminate). reflexivity.
      * rewrite (ev_Call_None_tail loc nargs st2 ck2 _ env body (Hgv' _) (Hfind _) ltac:(lia)).
        rewrite Hq0 by (try discriminate; intros ?n; discriminate). reflexivity.
    + split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
      split; reflexivity.
  - cbn in H. injection H as <- _. congruence.
  - cbn in H. injection H as <- _. congruence.
  - (* Return *)
    destruct caltyp as [[rts hdl]|].
    + cbn [negb] in Ert. apply Bool.negb_false_iff in Ert.
      destruct (LENGTH retvs =? LENGTH rts) eqn:Elr; cbn [negb] in H;
        [|injection H as <- _; congruence].
      destruct (OPT_MMAP (FLOOKUP (crepSem.locals s)) rts) as [vs0|] eqn:Ers;
        [|injection H as <- _; congruence].
      injection H as <- <-. apply N.eqb_eq in Elr.
      destruct (lhss_rel rts _ (locals st2) ctxt l (EVERY_IS_SOME_of_OPT_MMAP _ _ _ Ers) Ert S5)
        as (nl' & Enl & Lnl & Hdom & Hdist).
      assert (Hrv : rt_vars (vars ctxt) rts (vmax ctxt + 1) = nl') by (unfold rt_vars; rewrite Enl; reflexivity).
      pose proof (Hq 1 ltac:(discriminate) ltac:(intros n; discriminate)
                    ltac:(intros n; discriminate) ltac:(discriminate)) as T1.
      set (X := set_vars nl' (MAP wlab_wloc retvs)
                  (set_locals (inter (locals st2) l) (set_clock (clock t1 + 1) t1))).
      assert (HX : domain l SUBSET domain (locals X)).
      { intros k0 Hk0. unfold pred_set.IN in *. unfold X. loop_cbn.
        rewrite domain_lookup, lookup_alist_insert_any.
        destruct (ALOOKUP _ k0); [eexists; reflexivity|].
        apply domain_lookup. rewrite domain_inter. split; [apply Hsub, Hk0|exact Hk0]. }
      exists (ck1 + (ck2 + 1)), NONE, (dec_clock (set_locals (inter (locals X) l) X)). split.
       { intros M K A Z. pose proof (tick_price M (crepSem.clock s) Eck) as coef. pose proof (Z _ _ _ Ecode) as Bound. unfold covered in Bound. destruct Bound as [BC BC2].
         specialize (billck2 M 0 ltac:(lia) Z).
         cbn [resume crepSem.clock crepSem.set_locals crepSem.dec_clock crepSem.set_clock sb] in billck2.
         cbn [resume need crepSem.clock crepSem.set_locals crepSem.empty_locals crepSem.set_var];
         try (destruct caltyp as [[rts0 [[id ph0]|]]|]);try (destruct hdl as [[id ph0]|]);lia. } split.
      * cbv beta iota zeta. rewrite Hseq, Hrv.
        rewrite (ev_Call_Some_tail loc nargs nl' l st2 (ck2 + 1) _ env body _ _ (Hgv' _) (Hfind _)
                   ltac:(lia) Hdist Hsub).
        rewrite T1. cbn [nc_res].
        replace (LENGTH (MAP wlab_wloc retvs) =? LENGTH nl') with true
          by (symmetry; apply N.eqb_eq; rewrite Lnl, <- Elr, !LENGTH_length, length_map; reflexivity).
        cbn [negb]. rewrite ev_Skip. fold X.
        cbn [cut_res IS_SOME]. unfold cut_state.
        destruct (classical_dec _) as [_|Hn]; [|contradiction].
        match goal with |- context [(clock ?x =? 0)] =>
          replace (clock x =? 0) with false
            by (symmetry; apply N.eqb_neq; unfold X; cbn [clock set_clock set_locals set_vars]; lia) end.
        cbv beta iota. rewrite ev_Skip. reflexivity.
      * split; [unfold X; srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
        split; [reflexivity|]. cbn [nc_post].
        apply locals_rel_cut. unfold X. loop_cbn.
        apply locals_rel_upd_list; [apply locals_rel_cut; exact S5|exact Enl|exact Hdom|exact Hdist|].
        rewrite <- Elr. reflexivity.
    + injection H as <- <-. exists (ck1 + ck2), (SOME (Result (MAP wlab_wloc retvs))), t1. split.
       { intros M K A Z. pose proof (tick_price M (crepSem.clock s) Eck) as coef. pose proof (Z _ _ _ Ecode) as Bound. unfold covered in Bound. destruct Bound as [BC BC2].
         specialize (billck2 M 0 ltac:(lia) Z).
         cbn [resume crepSem.clock crepSem.set_locals crepSem.dec_clock crepSem.set_clock sb] in billck2.
         cbn [resume need crepSem.clock crepSem.set_locals crepSem.empty_locals crepSem.set_var];
         try (destruct caltyp as [[rts0 [[id ph0]|]]|]);try (destruct hdl as [[id ph0]|]);lia. } split.
      * cbv beta iota zeta. rewrite Hseq.
        rewrite (ev_Call_None_tail loc nargs st2 ck2 _ env body (Hgv' _) (Hfind _) ltac:(lia)).
        rewrite Hq0 by (try discriminate; intros ?n; discriminate). reflexivity.
      * split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
        split; reflexivity.
  - (* Exception *)
    destruct caltyp as [[rts [[eid' ph]|]]|].
    + cbn [negb] in Ert. apply Bool.negb_false_iff in Ert.
      set (en := vmax ctxt + 1).
      set (cpe := compile ctxt l ph).
      set (L2 := inter (locals st2) l).
      assert (Hlook : forall k, lookup en (locals (set_var en (Word eid)
                                 (set_locals L2 (set_clock k t1)))) = SOME (Word eid)).
      { intros k. cbn [set_var set_locals locals]. rewrite lookup_insert.
        destruct (decide (en = en)); [reflexivity|congruence]. }
      destruct (bool_decide (eid = eid')) eqn:Eeq.
      * apply bool_decide_spec in Eeq. subst eid'.
        set (sh := crepSem.set_locals (crepSem.locals s) stb).
        set (th := set_var en (Word eid) (set_locals L2 t1)).
        assert (Hrh : rels sh th ctxt l).
        { split; [unfold th, sh; pose proof Q1 as Q1'; srel Q1'|]. split; [exact Q2|].
          split; [exact Q3|]. split; [exact Q4|].
          apply locals_rel_insert_gt_vmax. split; [apply locals_rel_cut; exact S5|unfold en; lia]. }
        assert (Hlth : crepSem.eval_lt (ph, sh) (crepLang.Call (SOME (rts, SOME (eid, ph))) fname argexps, s)).
        { pose proof (crepSem.evaluate_clock _ _ _ _ Eb) as Hcb.
          unfold crepSem.eval_lt. cbn [fst snd]. left. unfold sh, sb in *.
          cbn [crepSem.set_locals crepSem.clock crepSem.dec_clock crepSem.set_clock] in *. lia. }
        destruct (IH ph sh Hlth res s1 th ctxt l H Hne Hrh)
          as (ck3 & q3 & t3 & billck3 & T3 & W1 & W2 & W3 & W4 & Eq3 & P3).
        assert (Hev : forall E3, evaluate (Seq Tick cpe,
                         set_var en (Word eid) (set_locals L2 (set_clock (clock t1 + (1 + ck3 + E3)) t1))) =
                       evaluate (cpe, set_clock (clock th + (ck3 + E3)) th)).
        { intros E3. rewrite ev_Seq. unfold_eval.
          cbn [set_var set_locals set_clock clock].
          match goal with |- context [(?x =? 0)] =>
            replace (x =? 0) with false by (symmetry; apply N.eqb_neq; lia) end.
          cbv beta iota.
          match goal with |- evaluate (?p, ?x) = evaluate (?p, ?y) =>
            replace x with y; [reflexivity|] end.
          apply loop_state_ext; unfold th; loop_cbn; try reflexivity. lia. }
        destruct q3 as [q3|].
        -- exists (ck1 + (ck2 + (1 + ck3 + 0))), (SOME q3), t3. split.
       { intros M K A Z. pose proof (tick_price M (crepSem.clock s) Eck) as coef. pose proof (Z _ _ _ Ecode) as Bound. unfold covered in Bound. destruct Bound as [BC BC2].
         specialize (billck2 M 0 ltac:(lia) Z).
         cbn [resume crepSem.clock crepSem.set_locals crepSem.dec_clock crepSem.set_clock sb] in billck2.
         specialize (billck3 M (K+2) A (carry _ _ _ _ _ Eb Z)).
         cbn [sh crepSem.clock crepSem.set_locals] in billck3.
         try (destruct res as [rr|]); cbn [resume need] in billck3 |- *;try discriminate;lia. } split.
           ++ cbv beta iota zeta. rewrite Hseq.
              rewrite (ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _ (Hgv' _) (Hfind _)
                         ltac:(lia) (Hrd rts Ert) Hsub).
              rewrite (Hq (1 + ck3 + 0)) by (try discriminate; intros ?n; discriminate).
              cbn [nc_res]. rewrite (ev_handler_if en eid cpe l _ eid (Hlook _)).
              unfold bool_decide at 1; destruct (decide (eid = eid)) as [_|Hn]; [|congruence]. cbn [negb].
              rewrite Hev. replace (ck3 + 0) with ck3 by lia. unfold cpe. rewrite T3. reflexivity.
           ++ repeat (split; [assumption|]). exact P3.
        -- assert (Hres : res = NONE) by (destruct res as [[]|]; cbn in Eq3; congruence).
           subst res. cbn [nc_post] in P3.
           assert (Hnt : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
           pose proof (ev_add1 _ _ _ _ _ T3 Hnt 2) as T3'.
           set (Y := set_locals (inter (locals t3) l) t3).
           exists (ck1 + (ck2 + (1 + ck3 + 2))), NONE, (set_locals (inter (locals Y) l) Y). split.
       { intros M K A Z. pose proof (tick_price M (crepSem.clock s) Eck) as coef. pose proof (Z _ _ _ Ecode) as Bound. unfold covered in Bound. destruct Bound as [BC BC2].
         specialize (billck2 M 0 ltac:(lia) Z).
         cbn [resume crepSem.clock crepSem.set_locals crepSem.dec_clock crepSem.set_clock sb] in billck2.
         specialize (billck3 M (K+2) A (carry _ _ _ _ _ Eb Z)).
         cbn [sh crepSem.clock crepSem.set_locals] in billck3.
         try (destruct res as [rr|]); cbn [resume need] in billck3 |- *;try discriminate;lia. } split.
           ++ cbv beta iota zeta. rewrite Hseq.
              rewrite (ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _ (Hgv' _) (Hfind _)
                         ltac:(lia) (Hrd rts Ert) Hsub).
              rewrite (Hq (1 + ck3 + 2)) by (try discriminate; intros ?n; discriminate).
              cbn [nc_res]. rewrite (ev_handler_if en eid cpe l _ eid (Hlook _)).
              unfold bool_decide at 1; destruct (decide (eid = eid)) as [_|Hn]; [|congruence]. cbn [negb].
              rewrite Hev. unfold cpe. rewrite T3'.
              assert (Hs3 : domain l SUBSET domain (locals t3)) by apply P3.
              replace (set_clock (clock t3 + 2) t3) with (set_clock (clock (set_clock (clock t3 + 1) t3) + 1)
                                                            (set_clock (clock t3 + 1) t3))
                by (apply loop_state_ext; loop_cbn; try reflexivity; lia).
              rewrite cut_exit by exact Hs3.
              replace (set_locals (inter (locals (set_clock (clock t3 + 1) t3)) l) (set_clock (clock t3 + 1) t3))
                with (set_clock (clock Y + 1) Y)
                by (apply loop_state_ext; unfold Y; loop_cbn; try reflexivity).
              rewrite cut_exit.
              2: { intros k0 Hk0. unfold pred_set.IN in *. unfold Y. loop_cbn. rewrite domain_inter.
                   split; [apply Hs3, Hk0|exact Hk0]. }
              cbv beta iota. apply ev_Skip.
           ++ split; [unfold Y; srel W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|].
              split; [reflexivity|]. cbn [nc_post]. unfold Y. loop_cbn.
              apply locals_rel_cut, locals_rel_cut. exact P3.
      * injection H as <- <-.
        exists (ck1 + ck2), (SOME (Exception (Word eid))),
          (call_env [] (set_var en (Word eid) (set_locals L2 (set_clock (clock t1 + 0) t1)))). split.
       { intros M K A Z. pose proof (tick_price M (crepSem.clock s) Eck) as coef. pose proof (Z _ _ _ Ecode) as Bound. unfold covered in Bound. destruct Bound as [BC BC2].
         specialize (billck2 M 0 ltac:(lia) Z).
         cbn [resume crepSem.clock crepSem.set_locals crepSem.dec_clock crepSem.set_clock sb] in billck2.
         cbn [resume need crepSem.clock crepSem.set_locals crepSem.empty_locals crepSem.set_var];
         try (destruct caltyp as [[rts0 [[id ph0]|]]|]);try (destruct hdl as [[id ph0]|]);lia. } split.
        -- cbv beta iota zeta. replace (ck1 + ck2) with (ck1 + (ck2 + 0)) by lia. rewrite Hseq.
           rewrite (ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _ (Hgv' _) (Hfind _)
                      ltac:(lia) (Hrd rts Ert) Hsub).
           rewrite (Hq 0) by (try discriminate; intros ?n; discriminate).
           cbn [nc_res]. rewrite (ev_handler_if en eid' cpe l _ eid (Hlook _)).
           rewrite Eeq. cbn [negb]. reflexivity.
        -- split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
           split; reflexivity.
    + cbn [negb] in Ert. apply Bool.negb_false_iff in Ert.
      injection H as <- <-.
      exists (ck1 + ck2), (SOME (Exception (Word eid))),
        (call_env [] (set_var (vmax ctxt + 1) (Word eid)
                        (set_locals (inter (locals st2) l) (set_clock (clock t1 + 0) t1)))). split.
       { intros M K A Z. pose proof (tick_price M (crepSem.clock s) Eck) as coef. pose proof (Z _ _ _ Ecode) as Bound. unfold covered in Bound. destruct Bound as [BC BC2].
         specialize (billck2 M 0 ltac:(lia) Z).
         cbn [resume crepSem.clock crepSem.set_locals crepSem.dec_clock crepSem.set_clock sb] in billck2.
         cbn [resume need crepSem.clock crepSem.set_locals crepSem.empty_locals crepSem.set_var];
         try (destruct caltyp as [[rts0 [[id ph0]|]]|]);try (destruct hdl as [[id ph0]|]);lia. } split.
      * cbv beta iota zeta. replace (ck1 + ck2) with (ck1 + (ck2 + 0)) by lia. rewrite Hseq.
        rewrite (ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _ (Hgv' _) (Hfind _)
                   ltac:(lia) (Hrd rts Ert) Hsub).
        rewrite (Hq 0) by (try discriminate; intros ?n; discriminate).
        cbn [nc_res]. unfold_eval. cbn [set_var set_locals locals]. rewrite lookup_insert.
        destruct (decide _) as [_|]; [|congruence]. reflexivity.
      * split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
        split; reflexivity.
    + injection H as <- <-. exists (ck1 + ck2), (SOME (Exception (Word eid))), t1. split.
       { intros M K A Z. pose proof (tick_price M (crepSem.clock s) Eck) as coef. pose proof (Z _ _ _ Ecode) as Bound. unfold covered in Bound. destruct Bound as [BC BC2].
         specialize (billck2 M 0 ltac:(lia) Z).
         cbn [resume crepSem.clock crepSem.set_locals crepSem.dec_clock crepSem.set_clock sb] in billck2.
         cbn [resume need crepSem.clock crepSem.set_locals crepSem.empty_locals crepSem.set_var];
         try (destruct caltyp as [[rts0 [[id ph0]|]]|]);try (destruct hdl as [[id ph0]|]);lia. } split.
      * cbv beta iota zeta. rewrite Hseq.
        rewrite (ev_Call_None_tail loc nargs st2 ck2 _ env body (Hgv' _) (Hfind _) ltac:(lia)).
        rewrite Hq0 by (try discriminate; intros ?n; discriminate). reflexivity.
      * split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
        split; reflexivity.
  - (* FinalFFI *)
    injection H as <- <-. exists (ck1 + ck2), (SOME (FinalFFI f)), t1. split.
       { intros M K A Z. pose proof (tick_price M (crepSem.clock s) Eck) as coef. pose proof (Z _ _ _ Ecode) as Bound. unfold covered in Bound. destruct Bound as [BC BC2].
         specialize (billck2 M 0 ltac:(lia) Z).
         cbn [resume crepSem.clock crepSem.set_locals crepSem.dec_clock crepSem.set_clock sb] in billck2.
         cbn [resume need crepSem.clock crepSem.set_locals crepSem.empty_locals crepSem.set_var];
         try (destruct caltyp as [[rts0 [[id ph0]|]]|]);try (destruct hdl as [[id ph0]|]);lia. } split.
    + destruct caltyp as [[rts hdl]|]; cbv beta iota zeta; rewrite Hseq.
      * cbn [negb] in Ert. apply Bool.negb_false_iff in Ert.
        rewrite (ev_Call_Some_tail loc nargs _ l st2 ck2 _ env body _ _ (Hgv' _) (Hfind _)
                   ltac:(lia) (Hrd rts Ert) Hsub).
        rewrite Hq0 by (try discriminate; intros ?n; discriminate). reflexivity.
      * rewrite (ev_Call_None_tail loc nargs st2 ck2 _ env body (Hgv' _) (Hfind _) ltac:(lia)).
        rewrite Hq0 by (try discriminate; intros ?n; discriminate). reflexivity.
    + split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
      split; reflexivity.
  - cbn in H. injection H as <- _. congruence.
Qed.

(*! HOL "cakeml/pancake/proofs/crep_to_loopProofScript.sml" "priced_ncompile_correct" *)

End NCompile.
