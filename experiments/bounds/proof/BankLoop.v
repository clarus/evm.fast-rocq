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

Lemma priced_nc_While s e c :
  (forall p' s', crepSem.eval_lt (p', s') (crepLang.While e c, s) -> priced_nc_P p' s') ->
  priced_nc_P (crepLang.While e c) s.
Proof.
  intros IH res s1 t ctxt l H Hne Hr. pose proof (crepSem.evaluate_clock _ _ _ _ H) as Fuel. crep_step H.
  destruct (crepSem.eval s e) as [[w]|] eqn:Ee; [|injection H as <- _; congruence].
  assert (Hk : crepSem.clock s = clock t) by apply (rels_clock _ _ _ _ Hr).
  assert (Hsub : domain l SUBSET domain (locals t)) by apply Hr.
  destruct Hr as (R1 & R2 & R3 & R4 & R5).
  cbn [compile].
  destruct (compile_exp ctxt (vmax ctxt + 1) l e) as [np [le [tmp nl]]] eqn:C.
  destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C) as (Ok & Le & El).
  assert (Hv : vmax ctxt < vmax ctxt + 1) by lia.
  destruct (negb (bool_decide (w = n2w 0))) eqn:Ew.
  - destruct (crepSem.clock s =? 0) eqn:Ec.
    + (* time out *)
      injection H as <- <-. apply N.eqb_eq in Ec.
      exists 0, (SOME TimeOut), (set_locals LN (set_locals (inter (locals t) l) t)). split; [apply unchanged; [assumption|intro; cbn [resume need];lia]|].
      rewrite set_clock_add0. split.
      { rewrite ev_Loop_eq. cbn [cut_res IS_SOME]. unfold cut_state.
        destruct (classical_dec _) as [_|Hn]; [|contradiction].
        match goal with |- context [(clock ?x =? 0)] =>
          replace (clock x =? 0) with true
            by (symmetry; apply N.eqb_eq; cbn [clock set_locals]; lia) end.
        reflexivity. }
      split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
      split; reflexivity.
    + (* iterate *)
      apply N.eqb_neq in Ec.
      set (u := dec_clock (set_locals (inter (locals t) l) t)).
      assert (Hru : rels (crepSem.dec_clock s) u ctxt l).
      { split; [unfold u; pose proof R1 as R1'; srel R1'|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
        apply locals_rel_cut; exact R5. }
      assert (Ee' : crepSem.eval (crepSem.dec_clock s) e = SOME (panSem.Word w))
        by (rewrite crepProps.eval_dec_clock; exact Ee).
      destruct Hru as (U1 & U2 & U3 & U4 & U5).
      destruct (priced_comp_exp_preserves_eval (crepSem.dec_clock s) e _ u ctxt (vmax ctxt + 1) l np le tmp nl
                  (conj Ee' (conj U1 (conj U2 (conj U3 (conj U4 (conj U5 (conj C Hv))))))))
        as (ck1 & st & rateck1 & E & Hle & S1 & S2 & S3 & S4 & S5).
      cbn [wlab_wloc] in Hle.
      rewrite El in S5. pose proof (locals_back ctxt l _ _ _ np U5 Ok S5) as Hl'.
      set (st' := set_var tmp (Word w) st).
      assert (Hr' : rels (crepSem.dec_clock s) st' ctxt l).
      { split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
        apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
      destruct (crepSem.evaluate (c, crepSem.dec_clock s)) as [r s1'] eqn:Ecv.
      assert (Hrne : r <> SOME crepSem.Error)
        by (intros ->; cbn in H; injection H as <- _; congruence).
      destruct (IH c (crepSem.dec_clock s) ltac:(crepProps.lt_tac) r s1' st' ctxt l Ecv Hrne Hr')
        as (ck2 & q & t2 & billck2 & T & Q1 & Q2 & Q3 & Q4 & Eq & P).
      pose proof (ev_while_body np le tmp (compile ctxt l c) l u st w ck1 E Hle) as HB.
      rewrite Ew in HB.
      assert (Htop : forall K, evaluate (Loop l (nested_seq (np ++ [Assign tmp le;
                         If NotEqual tmp (Imm (n2w 0)) (Seq (compile ctxt l c) (loopLang.Continue 0))
                            (loopLang.Break 0) l])) l, set_clock (clock t + (ck1 + K)) t) =
                       match (let '(r, s0) := cut_res l (evaluate (Seq (compile ctxt l c) (loopLang.Continue 0),
                                                set_clock (clock st' + K) st')) in
                              match r with NONE => evaluate (Skip, s0) | _ => (r, s0) end) with
                       | (NONE, s) => evaluate (Loop l (nested_seq (np ++ [Assign tmp le;
                         If NotEqual tmp (Imm (n2w 0)) (Seq (compile ctxt l c) (loopLang.Continue 0))
                            (loopLang.Break 0) l])) l, s)
                       | (SOME (Continue 0), s) => evaluate (Loop l (nested_seq (np ++ [Assign tmp le;
                         If NotEqual tmp (Imm (n2w 0)) (Seq (compile ctxt l c) (loopLang.Continue 0))
                            (loopLang.Break 0) l])) l, s)
                       | (SOME (Break 0), s) => cut_res l (NONE, s)
                       | (res, s) => (exit_loop res, s)
                       end).
      { intros K. rewrite ev_Loop_eq, cut_entry by (first [exact Hsub|rewrite <- Hk; exact Ec]).
        cbv beta iota. change (dec_clock (set_locals (inter (locals t) l) t)) with u.
        rewrite HB. reflexivity. }
      assert (Hnt : forall r', q = SOME r' -> r' <> TimeOut ->
                    forall j, evaluate (compile ctxt l c, set_clock (clock st' + (ck2 + j)) st') =
                              (q, set_clock (clock t2 + j) t2))
        by (intros r' -> Hr'' j; apply ev_add1; [exact T|intros Hc; injection Hc as Hc; exact (Hr'' Hc)]).
      destruct r as [[ | | k | k | vs | eid | f]|]; subst q.
      * congruence.
      * (* TimeOut *)
        injection H as <- <-. exists (ck1 + ck2), (SOME TimeOut), t2. split.
        { intros M K A Z. pose proof (tick_price M (crepSem.clock s) Ec) as coef. pose proof A as Top. cbn [ceiling] in A.
          specialize (billck2 M 0 ltac:(lia) Z).
          cbn [crepSem.clock crepSem.dec_clock crepSem.set_clock resume] in billck2.
          cbn [resume need]; lia. } split.
        { rewrite Htop, ev_Seq. rewrite T. reflexivity. }
        split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
        split; reflexivity.
      * (* Break *)
        destruct k as [|k].
        -- injection H as <- <-.
           exists (ck1 + (ck2 + 1)), NONE, (set_locals (inter (locals t2) l) t2). split.
        { intros M K A Z. pose proof (tick_price M (crepSem.clock s) Ec) as coef. pose proof A as Top. cbn [ceiling] in A.
          specialize (billck2 M 0 ltac:(lia) Z).
          cbn [crepSem.clock crepSem.dec_clock crepSem.set_clock resume] in billck2.
          cbn [resume need]; lia. } split.
           { rewrite Htop, ev_Seq. rewrite (Hnt (Break 0) eq_refl ltac:(discriminate) 1).
             cbn beta iota. cbn [cut_res IS_SOME]. apply cut_exit. apply P. }
           split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
           split; [reflexivity|]. apply locals_rel_cut. exact P.
        -- injection H as <- <-. exists (ck1 + ck2), (SOME (Break (N.pos k - 1))), t2. split.
        { intros M K A Z. pose proof (tick_price M (crepSem.clock s) Ec) as coef. pose proof A as Top. cbn [ceiling] in A.
          specialize (billck2 M 0 ltac:(lia) Z).
          cbn [crepSem.clock crepSem.dec_clock crepSem.set_clock resume] in billck2.
          cbn [resume need]; lia. } split.
           { rewrite Htop, ev_Seq. replace (clock st' + ck2) with (clock st' + (ck2 + 0)) by lia.
             rewrite (Hnt (Break (N.pos k)) eq_refl ltac:(discriminate) 0). rewrite N.add_0_r, set_clock_id. reflexivity. }
           split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
           split; [reflexivity|exact P].
      * (* Continue *)
        destruct k as [|k].
        -- assert (Hlt : crepSem.eval_lt (crepLang.While e c, s1') (crepLang.While e c, s)).
           { pose proof (crepSem.evaluate_clock _ _ _ _ Ecv) as Hc1.
             unfold crepSem.eval_lt. cbn [fst snd]. left. cbn [crepSem.dec_clock crepSem.set_clock
               crepSem.clock] in Hc1. lia. }
           destruct (IH _ _ Hlt res s1 t2 ctxt l H Hne
                       (conj Q1 (conj Q2 (conj Q3 (conj Q4 P)))))
             as (ck3 & q3 & t3 & billck3 & T3 & W1 & W2 & W3 & W4 & Eq3 & P3).
           exists (ck1 + (ck2 + ck3)), q3, t3. split.
        { intros M K A Z. pose proof (tick_price M (crepSem.clock s) Ec) as coef. pose proof A as Top. cbn [ceiling] in A.
          specialize (billck2 M 0 ltac:(lia) Z).
          cbn [crepSem.clock crepSem.dec_clock crepSem.set_clock resume] in billck2.
          specialize (billck3 M K Top (carry _ _ _ _ _ Ecv Z)). lia. } split.
           { rewrite Htop, ev_Seq. rewrite (Hnt (Continue 0) eq_refl ltac:(discriminate) ck3).
             cbn [nc_res cut_res IS_SOME]. cbv beta iota zeta. cbn [compile] in T3.
             rewrite C in T3. exact T3. }
           repeat (split; [assumption|]). exact P3.
        -- injection H as <- <-. exists (ck1 + ck2), (SOME (Continue (N.pos k - 1))), t2. split.
        { intros M K A Z. pose proof (tick_price M (crepSem.clock s) Ec) as coef. pose proof A as Top. cbn [ceiling] in A.
          specialize (billck2 M 0 ltac:(lia) Z).
          cbn [crepSem.clock crepSem.dec_clock crepSem.set_clock resume] in billck2.
          cbn [resume need]; lia. } split.
           { rewrite Htop, ev_Seq. replace (clock st' + ck2) with (clock st' + (ck2 + 0)) by lia.
             rewrite (Hnt (Continue (N.pos k)) eq_refl ltac:(discriminate) 0). rewrite N.add_0_r, set_clock_id. reflexivity. }
           split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
           split; [reflexivity|exact P].
      * (* Return *)
        injection H as <- <-. exists (ck1 + ck2), (SOME (Result (MAP wlab_wloc vs))), t2. split.
        { intros M K A Z. pose proof (tick_price M (crepSem.clock s) Ec) as coef. pose proof A as Top. cbn [ceiling] in A.
          specialize (billck2 M 0 ltac:(lia) Z).
          cbn [crepSem.clock crepSem.dec_clock crepSem.set_clock resume] in billck2.
          cbn [resume need]; lia. } split.
        { rewrite Htop, ev_Seq. rewrite T. reflexivity. }
        split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
        split; reflexivity.
      * (* Exception *)
        injection H as <- <-. exists (ck1 + ck2), (SOME (Exception (Word eid))), t2. split.
        { intros M K A Z. pose proof (tick_price M (crepSem.clock s) Ec) as coef. pose proof A as Top. cbn [ceiling] in A.
          specialize (billck2 M 0 ltac:(lia) Z).
          cbn [crepSem.clock crepSem.dec_clock crepSem.set_clock resume] in billck2.
          cbn [resume need]; lia. } split.
        { rewrite Htop, ev_Seq. rewrite T. reflexivity. }
        split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
        split; reflexivity.
      * (* FinalFFI *)
        injection H as <- <-. exists (ck1 + ck2), (SOME (FinalFFI f)), t2. split.
        { intros M K A Z. pose proof (tick_price M (crepSem.clock s) Ec) as coef. pose proof A as Top. cbn [ceiling] in A.
          specialize (billck2 M 0 ltac:(lia) Z).
          cbn [crepSem.clock crepSem.dec_clock crepSem.set_clock resume] in billck2.
          cbn [resume need]; lia. } split.
        { rewrite Htop, ev_Seq. rewrite T. reflexivity. }
        split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
        split; reflexivity.
      * (* NONE *)
        assert (Hlt : crepSem.eval_lt (crepLang.While e c, s1') (crepLang.While e c, s)).
        { pose proof (crepSem.evaluate_clock _ _ _ _ Ecv) as Hc1.
          unfold crepSem.eval_lt. cbn [fst snd]. left. cbn [crepSem.dec_clock crepSem.set_clock
            crepSem.clock] in Hc1. lia. }
        destruct (IH _ _ Hlt res s1 t2 ctxt l H Hne (conj Q1 (conj Q2 (conj Q3 (conj Q4 P)))))
          as (ck3 & q3 & t3 & billck3 & T3 & W1 & W2 & W3 & W4 & Eq3 & P3).
        exists (ck1 + (ck2 + ck3)), q3, t3. split.
        { intros M K A Z. pose proof (tick_price M (crepSem.clock s) Ec) as coef. pose proof A as Top. cbn [ceiling] in A.
          specialize (billck2 M 0 ltac:(lia) Z).
          cbn [crepSem.clock crepSem.dec_clock crepSem.set_clock resume] in billck2.
          specialize (billck3 M K Top (carry _ _ _ _ _ Ecv Z)). lia. } split.
        { rewrite Htop, ev_Seq.
          assert (Hnt0 : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
          rewrite (ev_add1 _ _ _ _ _ T Hnt0 ck3). cbv beta iota.
          unfold_eval. cbv beta iota. cbn [cut_res IS_SOME]. cbv beta iota zeta.
          cbn [compile] in T3. rewrite C in T3. exact T3. }
        repeat (split; [assumption|]). exact P3.
  - (* condition false *)
    injection H as <- <-.
    set (u := set_locals (inter (locals t) l) t).
    assert (Hru : rels s u ctxt l).
    { split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
      apply locals_rel_cut; exact R5. }
    destruct Hru as (U1 & U2 & U3 & U4 & U5).
    destruct (priced_comp_exp_preserves_eval s e _ u ctxt (vmax ctxt + 1) l np le tmp nl
                (conj Ee (conj U1 (conj U2 (conj U3 (conj U4 (conj U5 (conj C Hv))))))))
      as (ck1 & st & rateck1 & E & Hle & S1 & S2 & S3 & S4 & S5).
    cbn [wlab_wloc] in Hle.
    rewrite El in S5. pose proof (locals_back ctxt l _ _ _ np U5 Ok S5) as Hl'.
    pose proof (ev_while_body np le tmp (compile ctxt l c) l u st w ck1 E Hle) as HB.
    rewrite Ew in HB.
    set (st' := set_var tmp (Word w) st).
    assert (Hl2 : locals_rel ctxt l (crepSem.locals s) (locals st'))
      by (apply locals_rel_insert_gt_vmax; split; [exact Hl'|lia]).
    exists (ck1 + 2), NONE, (set_locals (inter (locals st') l) st'). split; [apply unchanged; [assumption|intro; cbn [resume need];lia]|]. split.
    { rewrite ev_Loop_eq. replace (clock t + (ck1 + 2)) with (clock t + ((ck1 + 1) + 1)) by lia.
      rewrite cut_entry2 by exact Hsub. cbv beta iota. change (set_locals (inter (locals t) l) t) with u.
      rewrite HB. unfold_eval. cbv beta iota.
      cbn [cut_res IS_SOME]. cbv beta iota.
      change (set_clock (clock st + 1) (set_var tmp (Word w) st)) with (set_clock (clock st' + 1) st').
      apply cut_exit. apply Hl2. }
    split; [unfold st'; srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
    split; [reflexivity|]. apply locals_rel_cut; exact Hl2.
Qed.



(** ** Function calls *)



End NCompile.
