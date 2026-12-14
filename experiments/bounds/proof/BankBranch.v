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

Ltac crep_step H := rewrite crep_unfold in H; cbn [crepSem.evaluate_body] in H;
  unfold crepSem.fcl in H; rewrite ?crepSem.fix_clock_evaluate in H; cbn beta in H.

Lemma priced_nc_If s e c1 c2 :
  (forall p' s', crepSem.eval_lt (p', s') (crepLang.If e c1 c2, s) -> priced_nc_P p' s') ->
  priced_nc_P (crepLang.If e c1 c2) s.
Proof.
  intros IH res s1 t ctxt l H Hne Hr. crep_step H.
  destruct (crepSem.eval s e) as [[w]|] eqn:Ee; [|injection H as <- _; congruence].
  set (c := if negb (bool_decide (w = n2w 0)) then c1 else c2) in H.
  destruct Hr as (R1 & R2 & R3 & R4 & R5).
  cbn [compile].
  destruct (compile_exp ctxt (vmax ctxt + 1) l e) as [np [le [tmp nl]]] eqn:C.
  destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C) as (Ok & Le & El).
  assert (Hv : vmax ctxt < vmax ctxt + 1) by lia.
  destruct (priced_comp_exp_preserves_eval s e _ t ctxt (vmax ctxt + 1) l np le tmp nl
              (conj Ee (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj C Hv))))))))
    as (ck1 & st & rateck1 & E & Hle & S1 & S2 & S3 & S4 & S5).
  cbn [wlab_wloc] in Hle.
  rewrite El in S5. pose proof (locals_back ctxt l _ _ _ np R5 Ok S5) as Hl'.
  set (st' := set_var tmp (Word w) st).
  assert (Hr' : rels s st' ctxt l).
  { split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
    apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
  destruct (IH c s ltac:(unfold c; destruct (negb _); crepProps.lt_tac) res s1 st' ctxt l H Hne Hr')
    as (ck2 & q & t1 & billck2 & T & Q1 & Q2 & Q3 & Q4 & Eq & P).
  assert (Hbr : forall k, evaluate (nested_seq (np ++ [Assign tmp le;
                   If NotEqual tmp (Imm (n2w 0)) (compile ctxt l c1) (compile ctxt l c2) l]),
                   set_clock (clock t + (ck1 + k)) t) =
                 let '(r, s0) := cut_res l (evaluate (compile ctxt l c, set_clock (clock st + k) st'))
                 in match r with NONE => evaluate (Skip, s0) | _ => (r, s0) end).
  { intros k. assert (Hnt : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
    rewrite (ev_nested_app _ _ _ _ (ev_add1 _ _ _ _ _ E Hnt k)). cbn [nested_seq].
    rewrite ev_Seq, (ev_Assign _ _ _ (Word w)) by (rewrite eval_set_clock; exact Hle).
    cbv beta iota. rewrite ev_Seq. unfold_eval.
    cbn [set_var set_locals set_clock locals get_var_imm]. rewrite lookup_insert.
    destruct (decide (tmp = tmp)) as [_|]; [|congruence]. cbv beta iota zeta.
    cbn [word_cmp]. unfold c. destruct (negb _); reflexivity. }
  destruct res as [r|].
  - exists (ck1 + ck2), q, t1.
    split.
    { intros M K A Z. cbn [ceiling] in A.
      assert (B : ceiling c <= M) by (unfold c; destruct (negb _);lia).
      specialize (billck2 M (K+1) B Z).
      cbn [resume need] in *; unfold c in billck2;destruct (negb _) in billck2;lia. } split.
    + rewrite Hbr. change (clock st) with (clock st'). rewrite T. subst q.
      destruct r; reflexivity.
    + repeat (split; [assumption|]). exact P.
  - cbn [nc_res nc_post] in Eq, P. subst q.
    assert (Hnt : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
    pose proof (ev_add1 _ _ _ _ _ T Hnt 1) as T1.
    exists (ck1 + (ck2 + 1)), NONE,
      (dec_clock (set_locals (inter (locals t1) l) (set_clock (clock t1 + 1) t1))).
    split.
    { intros M K A Z. cbn [ceiling] in A.
      assert (B : ceiling c <= M) by (unfold c; destruct (negb _);lia).
      specialize (billck2 M (K+1) B Z).
      cbn [resume need] in *; unfold c in billck2;destruct (negb _) in billck2;lia. }
    split.
    + rewrite Hbr. change (clock st) with (clock st'). rewrite T1.
      cbn [cut_res IS_SOME]. unfold cut_state. cbn [locals set_clock].
      destruct (classical_dec _) as [_|Hn]; [|exfalso; apply Hn; apply P].
      match goal with |- context [(clock ?x =? 0)] =>
        replace (clock x =? 0) with false
          by (symmetry; apply N.eqb_neq; cbn [clock set_clock set_locals]; lia) end.
      cbv beta iota. apply ev_Skip.
    + split.
      { destruct Q1 as (A1 & A2 & A3 & A4 & A5 & A6 & A7). unfold state_rel. loop_cbn.
        repeat split; try assumption. lia. }
      split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|]. split; [reflexivity|].
      apply locals_rel_cut. exact P.
Qed.

Lemma priced_nc_Dec s v e prog :
  (forall p' s', crepSem.eval_lt (p', s') (crepLang.Dec v e prog, s) -> priced_nc_P p' s') ->
  priced_nc_P (crepLang.Dec v e prog) s.
Proof.
  intros IH res s1 t ctxt l H Hne Hr. crep_step H.
  destruct (crepSem.eval s e) as [value|] eqn:Ee; [|injection H as <- _; congruence].
  set (sv := crepSem.set_locals (crepSem.locals s |+ (v, value)) s) in H.
  destruct (crepSem.evaluate (prog, sv)) as [r0 st0] eqn:Ep. injection H as <- <-.
  destruct Hr as (R1 & R2 & R3 & R4 & R5).
  cbn [compile].
  destruct (compile_exp ctxt (vmax ctxt + 1) l e) as [p [le [tmp nl]]] eqn:C.
  destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C) as (Ok & Le & El).
  assert (Hv : vmax ctxt < vmax ctxt + 1) by lia.
  destruct (priced_comp_exp_preserves_eval s e _ t ctxt (vmax ctxt + 1) l p le tmp nl
              (conj Ee (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj C Hv))))))))
    as (ck1 & st & rateck1 & E & Hle & S1 & S2 & S3 & S4 & S5).
  rewrite El in S5. pose proof (locals_back ctxt l _ _ _ p R5 Ok S5) as Hl'.
  set (st1 := set_var tmp (wlab_wloc value) st).
  assert (Hvt : vmax ctxt < tmp) by lia.
  assert (Hr1 : rels sv st1 (dec_ctxt ctxt v tmp) (insert tmp tt l)).
  { split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
    apply dec_locals_rel; assumption. }
  destruct (IH prog sv ltac:(unfold sv; crepProps.lt_tac) r0 st0 st1 _ _ Ep Hne Hr1)
    as (ck2 & q & t1 & billck2 & T & Q1 & Q2 & Q3 & Q4 & Eq & P).
  exists (ck1 + ck2), q, t1. split.
  { intros M K A Z. specialize (billck2 M K A Z).
    cbn [need crepSem.clock crepSem.set_locals sv] in billck2 |- *. lia. } split.
  { rewrite ev_Seq.
    assert (Hnt : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
    rewrite (ev_add1 _ _ _ _ _ E Hnt ck2). cbv beta iota.
    rewrite ev_Seq, (ev_Assign _ _ _ (wlab_wloc value)) by (rewrite eval_set_clock; exact Hle).
    cbv beta iota. rewrite set_var_set_clock. change (clock st) with (clock st1).
    exact T. }
  split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
  split; [exact Eq|].
  assert (Hpost : (r0 = NONE \/ (exists n, r0 = SOME (crepSem.Break n)) \/
                   (exists n, r0 = SOME (crepSem.Continue n))) ->
                  locals_rel ctxt l (crepSem.res_var (crepSem.locals st0)
                                       (v, FLOOKUP (crepSem.locals s) v)) (locals t1)).
  { intros Hr0.
    assert (P' : locals_rel (dec_ctxt ctxt v tmp) (insert tmp tt l) (crepSem.locals st0) (locals t1))
      by (destruct Hr0 as [->|[[n ->]|[n ->]]]; exact P).
    apply (dec_post ctxt l v tmp); [apply R5|apply R5|exact Hvt|exact P'|].
    intros pv Hpv. destruct (proj2 (proj2 (proj2 R5)) v pv Hpv) as (n0 & Hn0 & Hn0d & _).
    exists n0. split; [exact Hn0|]. split; [exact Hn0d|].
    pose proof (lookup_of_locals_rel ctxt l _ _ v pv n0 Hl' Hpv Hn0) as Hlk.
    assert (Hn0t : n0 <> tmp) by (pose proof (proj1 (proj2 R5) _ _ Hn0); lia).
    rewrite (unassigned_vars_evaluate_same (compile (dec_ctxt ctxt v tmp) (insert tmp tt l) prog)
                  (set_clock (clock st1 + ck2) st1) q t1 n0 (wlab_wloc pv)).
    - cbn [set_clock locals st1 set_var set_locals]. rewrite lookup_insert.
      destruct (decide (n0 = tmp)); [contradiction|exact Hlk].
    - split; [exact T|]. split.
      { subst q. destruct Hr0 as [->|[[n ->]|[n ->]]]; cbn [nc_res];
          [left; reflexivity|right; right; eexists; reflexivity|right; left; eexists; reflexivity]. }
      split.
      { cbn [set_clock locals st1 set_var set_locals]. rewrite lookup_insert.
        destruct (decide (n0 = tmp)); [contradiction|exact Hlk]. }
      split.
      { apply not_mem_context_assigned_mem_gt. split; [apply dec_ctxt_max; [apply R5|exact Hvt]|].
        split; [|cbn [dec_ctxt vmax]; pose proof (proj1 (proj2 R5) _ _ Hn0); lia].
        intros v' m Hf. cbn [dec_ctxt vars] in Hf. rewrite FLOOKUP_UPDATE in Hf.
        destruct (decide (v = v')) as [->|Hne'].
        - injection Hf as <-. exact Hn0t.
        - intros Heq. apply Hne'. rewrite <- Heq in Hf.
          exact (proj1 R5 v v' n0 n0 (conj Hn0 (conj Hf eq_refl))). }
      apply member_cutset_survives_comp_prog. unfold pred_set.IN in *. rewrite domain_insert.
      right; exact Hn0d. }
  destruct r0 as [[]|]; cbn [nc_post]; try exact Logic.I.
  - congruence.
  - apply Hpost; right; left; eexists; reflexivity.
  - apply Hpost; right; right; eexists; reflexivity.
  - apply Hpost; left; reflexivity.
Qed.


End NCompile.
