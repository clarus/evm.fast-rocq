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
From Candidate Require Import CrepWeight BankWeight CrepExpr .
Section NCompile.
Context {a : N} {ffi_t : Type}.
Implicit Types (s : crepSem.state a ffi_t) (t : loopSem.state a ffi_t).

Theorem priced_comp_exp_preserves_eval : forall s (e : crepLang.exp a) v t ctxt tmp l p le ntmp nl,
  crepSem.eval s e = SOME v /\
  state_rel s t /\ mem_rel (crepSem.memory s) (memory t) (crepSem.memaddrs s) /\
  globals_rel (crepSem.globals s) (globals t) /\
  code_rel ctxt (crepSem.code s) (code t) /\
  locals_rel ctxt l (crepSem.locals s) (locals t) /\
  compile_exp ctxt tmp l e = (p, (le, (ntmp, nl))) /\
  vmax ctxt < tmp ->
  exists ck st, ck = comparisons e /\ evaluate (nested_seq p, set_clock (clock t + ck) t) = (NONE, st) /\
    eval st le = SOME (wlab_wloc v) /\
    state_rel s st /\ mem_rel (crepSem.memory s) (memory st) (crepSem.memaddrs s) /\
    globals_rel (crepSem.globals s) (globals st) /\
    code_rel ctxt (crepSem.code s) (code st) /\
    locals_rel ctxt nl (crepSem.locals s) (locals st).
Proof.
  intros s e v t ctxt tmp l p le ntmp nl (He & H1 & H2 & H3 & H4 & H5 & Hc & Hv).
  destruct (priced_pe_all e s v t ctxt tmp l p le ntmp nl He (conj H1 (conj H2 (conj H3 (conj H4 H5))))
              Hc Hv) as (ck & st & rateck & E & Hle & Hr).
  exists ck, st. split; [exact rateck|]. split; [exact E|]. split; [exact Hle|]. exact Hr.
Qed.

(*! HOL "cakeml/pancake/proofs/crep_to_loopProofScript.sml" "priced_comp_exps_preserves_eval" *)
Theorem priced_comp_exps_preserves_eval : forall (es : list (crepLang.exp a)) s vs t ctxt tmp l p les ntmp nl,
  OPT_MMAP (crepSem.eval s) es = SOME vs /\
  state_rel s t /\ mem_rel (crepSem.memory s) (memory t) (crepSem.memaddrs s) /\
  globals_rel (crepSem.globals s) (globals t) /\
  code_rel ctxt (crepSem.code s) (code t) /\
  locals_rel ctxt l (crepSem.locals s) (locals t) /\
  compile_exps ctxt tmp l es = (p, (les, (ntmp, nl))) /\
  vmax ctxt < tmp ->
  exists ck st, ck = countList es /\ evaluate (nested_seq p, set_clock (clock t + ck) t) = (NONE, st) /\
    OPT_MMAP (eval st) les = SOME (MAP wlab_wloc vs) /\
    state_rel s st /\ mem_rel (crepSem.memory s) (memory st) (crepSem.memaddrs s) /\
    globals_rel (crepSem.globals s) (globals st) /\
    code_rel ctxt (crepSem.code s) (code st) /\
    locals_rel ctxt nl (crepSem.locals s) (locals st).
Proof.
  intros es s vs t ctxt tmp l p les ntmp nl (He & H1 & H2 & H3 & H4 & H5 & Hc & Hv).
  assert (HF : Forall (@priced_pe_exp a ffi_t) es) by (apply Forall_forall; intros e _; apply priced_pe_all).
  destruct (priced_pe_exps_of es HF s vs t ctxt tmp l p les ntmp nl He
              (conj H1 (conj H2 (conj H3 (conj H4 H5)))) Hc Hv) as (ck & st & rateck & E & Hle & Hr).
  exists ck, st. split; [exact rateck|]. split; [exact E|]. split; [exact Hle|]. exact Hr.
Qed.

Definition priced_nc_P (v : crepLang.prog a) s : Prop :=
  forall res s1 t ctxt l,
    crepSem.evaluate (v, s) = (res, s1) -> res <> SOME crepSem.Error -> rels s t ctxt l ->
    exists ck res1 t1, credit v s res s1 ck /\
      evaluate (compile ctxt l v, set_clock (clock t + ck) t) = (res1, t1) /\
      state_rel s1 t1 /\ mem_rel (crepSem.memory s1) (memory t1) (crepSem.memaddrs s1) /\
      globals_rel (crepSem.globals s1) (globals t1) /\
      code_rel ctxt (crepSem.code s1) (code t1) /\
      res1 = nc_res res /\ nc_post ctxt l res s1 t1.

Lemma crep_unfold (p : crepLang.prog a) s :
  crepSem.evaluate (p, s) =
  crepSem.evaluate_body (fun p' s' => crepSem.evaluate (p', s'))
                        (fun p' s' => crepSem.evaluate (p', s')) p s.
Proof. apply crepProps.evaluate_unfold. Qed.

Ltac crep_step H := rewrite crep_unfold in H; cbn [crepSem.evaluate_body] in H;
  unfold crepSem.fcl in H; rewrite ?crepSem.fix_clock_evaluate in H; cbn beta in H.

(** Finish with the target state, [ck] given. *)
Lemma priced_nc_finish ck res1 t1 s1 ctxt l res t v s : credit v s res s1 ck ->
  evaluate (compile ctxt l v, set_clock (clock t + ck) t) = (res1, t1) ->
  state_rel s1 t1 -> mem_rel (crepSem.memory s1) (memory t1) (crepSem.memaddrs s1) ->
  globals_rel (crepSem.globals s1) (globals t1) -> code_rel ctxt (crepSem.code s1) (code t1) ->
  res1 = nc_res res ->
  (forall n, res <> SOME (crepSem.Break n)) -> (forall n, res <> SOME (crepSem.Continue n)) ->
  res <> SOME crepSem.Error -> res <> NONE ->
  exists ck res1 t1, credit v s res s1 ck /\
    evaluate (compile ctxt l v, set_clock (clock t + ck) t) = (res1, t1) /\
    state_rel s1 t1 /\ mem_rel (crepSem.memory s1) (memory t1) (crepSem.memaddrs s1) /\
    globals_rel (crepSem.globals s1) (globals t1) /\
    code_rel ctxt (crepSem.code s1) (code t1) /\
    res1 = nc_res res /\ nc_post ctxt l res s1 t1.
Proof.
  intros Bill E H1 H2 H3 H4 Hres Hb Hc He Hn.
  exists ck, res1, t1. split;[exact Bill|]. do 5 (split; [assumption|]). split; [exact Hres|].
  destruct res as [[]|]; cbn; try exact Logic.I; try congruence;
    try (exfalso; eapply Hb; reflexivity); try (exfalso; eapply Hc; reflexivity).
Qed.

Lemma priced_nc_finish_rel ck res1 t1 s1 ctxt l res t v s : credit v s res s1 ck ->
  evaluate (compile ctxt l v, set_clock (clock t + ck) t) = (res1, t1) ->
  rels s1 t1 ctxt l -> res1 = nc_res res -> res <> SOME crepSem.Error ->
  exists ck res1 t1, credit v s res s1 ck /\
    evaluate (compile ctxt l v, set_clock (clock t + ck) t) = (res1, t1) /\
    state_rel s1 t1 /\ mem_rel (crepSem.memory s1) (memory t1) (crepSem.memaddrs s1) /\
    globals_rel (crepSem.globals s1) (globals t1) /\
    code_rel ctxt (crepSem.code s1) (code t1) /\
    res1 = nc_res res /\ nc_post ctxt l res s1 t1.
Proof.
  intros Bill E (H1 & H2 & H3 & H4 & H5) Hres He.
  exists ck, res1, t1. split;[exact Bill|]. do 5 (split; [assumption|]). split; [exact Hres|].
  destruct res as [[]|]; cbn; try exact Logic.I; try congruence; exact H5.
Qed.

Lemma priced_nc_Skip s : priced_nc_P crepLang.Skip s.
Proof.
  intros res s1 t ctxt l H Hne Hr. pose proof (crepSem.evaluate_clock _ _ _ _ H) as Fuel. crep_step H. injection H as <- <-.
  eapply (priced_nc_finish_rel 0 NONE t); [apply unchanged; [assumption|intro;cbn [resume need];lia]| rewrite set_clock_add0; apply ev_Skip|exact Hr|reflexivity|exact Hne].
Qed.

Lemma priced_nc_Break s n : priced_nc_P (crepLang.Break n) s.
Proof.
  intros res s1 t ctxt l H Hne Hr. pose proof (crepSem.evaluate_clock _ _ _ _ H) as Fuel. crep_step H. injection H as <- <-.
  eapply (priced_nc_finish_rel 0 (SOME (Break n)) t); [apply unchanged; [assumption|intro;cbn [resume need];lia]| |exact Hr|reflexivity|exact Hne].
  rewrite set_clock_add0. cbn [compile]. unfold_eval. reflexivity.
Qed.

Lemma priced_nc_Continue s n : priced_nc_P (crepLang.Continue n) s.
Proof.
  intros res s1 t ctxt l H Hne Hr. pose proof (crepSem.evaluate_clock _ _ _ _ H) as Fuel. crep_step H. injection H as <- <-.
  eapply (priced_nc_finish_rel 0 (SOME (Continue n)) t); [apply unchanged; [assumption|intro;cbn [resume need];lia]| |exact Hr|reflexivity|exact Hne].
  rewrite set_clock_add0. cbn [compile]. unfold_eval. reflexivity.
Qed.

Lemma rels_dec_clock s t ctxt l :
  rels s t ctxt l -> rels (crepSem.dec_clock s) (dec_clock t) ctxt l.
Proof.
  intros ((H1 & H2 & H3 & H4 & H5 & H6 & H7) & R2 & R3 & R4 & R5).
  split; [|exact (conj R2 (conj R3 (conj R4 R5)))].
  repeat split; try assumption. cbn [crepSem.dec_clock dec_clock crepSem.set_clock set_clock
                                    crepSem.clock clock]. rewrite H3. reflexivity.
Qed.

Lemma priced_nc_Tick s : priced_nc_P crepLang.Tick s.
Proof.
  intros res s1 t ctxt l H Hne Hr. pose proof (crepSem.evaluate_clock _ _ _ _ H) as Fuel. crep_step H.
  assert (Hc : crepSem.clock s = clock t) by apply (rels_clock _ _ _ _ Hr).
  destruct (crepSem.clock s =? 0) eqn:Ec; injection H as <- <-.
  - eapply (priced_nc_finish 0 (SOME TimeOut) (set_locals LN t)).
    + apply unchanged; [assumption|intro;cbn [resume need];lia].
    + rewrite set_clock_add0. cbn [compile]. unfold_eval. rewrite <- Hc, Ec. reflexivity.
    + apply Hr.
    + apply Hr.
    + apply Hr.
    + apply Hr.
    + reflexivity.
    + intros n Hn; discriminate.
    + intros n Hn; discriminate.
    + discriminate.
    + discriminate.
  - eapply (priced_nc_finish_rel 0 NONE (dec_clock t)).
    + apply unchanged; [assumption|intro;cbn [resume need];lia].
    + rewrite set_clock_add0. cbn [compile]. unfold_eval. rewrite <- Hc, Ec. reflexivity.
    + apply rels_dec_clock; exact Hr.
    + reflexivity.
    + discriminate.
Qed.

Lemma priced_nc_Raise s eid : priced_nc_P (crepLang.Raise eid) s.
Proof.
  intros res s1 t ctxt l H Hne Hr. pose proof (crepSem.evaluate_clock _ _ _ _ H) as Fuel. crep_step H. injection H as <- <-.
  exists 0, (SOME (Exception (Word eid))),
    (call_env [] (set_var (vmax ctxt + 1) (Word eid) t)). split; [apply unchanged; [assumption|intro; cbn [resume need];lia]|].
  rewrite set_clock_add0. split.
  { cbn [compile]. rewrite ev_Seq, (ev_Assign _ _ _ (Word eid)) by reflexivity. cbv beta iota.
    unfold_eval. cbn [set_var set_locals locals]. rewrite lookup_insert.
    destruct (decide (vmax ctxt + 1 = vmax ctxt + 1)); [reflexivity|congruence]. }
  destruct Hr as (R1 & R2 & R3 & R4 & R5).
  split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
  split; [reflexivity|exact Logic.I].
Qed.

Lemma priced_nc_Seq c1 c2 s :
  (forall p' s', crepSem.eval_lt (p', s') (crepLang.Seq c1 c2, s) -> priced_nc_P p' s') ->
  priced_nc_P (crepLang.Seq c1 c2) s.
Proof.
  intros IH res s1 t ctxt l H Hne Hr. crep_step H.
  destruct (crepSem.evaluate (c1, s)) as [r1 s'] eqn:E1.
  assert (Hr1 : r1 <> SOME crepSem.Error)
    by (intros ->; injection H as <- _; exact (Hne eq_refl)).
  destruct (IH c1 s ltac:(crepProps.lt_tac) r1 s' t ctxt l E1 Hr1 Hr)
    as (ck1 & q1 & t1 & B1 & T1 & R1 & R2 & R3 & R4 & Eq1 & P1).
  destruct r1 as [r1|].
  - injection H as <- <-. exists ck1, q1, t1. split.
    { intros m k A Z. cbn [ceiling] in A.
      exact (B1 m (need c2 k) ltac:(lia) Z). } split.
    + cbn [compile]. unfold_eval. rewrite T1. subst q1. destruct r1; reflexivity.
    + repeat (split; [assumption|]). exact P1.
  - cbn [nc_res nc_post] in Eq1, P1. subst q1.
    destruct (IH c2 s' ltac:(crepProps.lt_tac) res s1 t1 ctxt l H Hne
                (conj R1 (conj R2 (conj R3 (conj R4 P1)))))
      as (ck2 & q2 & t2 & B2 & T2 & S1 & S2 & S3 & S4 & Eq2 & P2).
    exists (ck1 + ck2), q2, t2. split.
    { intros m k A Z. cbn [ceiling] in A.
      specialize (B1 m (need c2 k) ltac:(lia) Z).
      specialize (B2 m k ltac:(lia) (carry _ _ _ _ _ E1 Z)).
      cbn [resume] in B1. cbn [need]. lia. } split.
    + assert (Hnt : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
      pose proof (evaluate_add_clock_eq _ _ _ _ ck2 (conj T1 Hnt)) as T1'.
      rewrite set_clock_set_clock in T1'. cbn [clock set_clock] in T1'.
      rewrite <- N.add_assoc in T1'.
      cbn [compile]. unfold_eval. rewrite T1'. exact T2.
    + repeat (split; [assumption|]). exact P2.
Qed.

Lemma priced_nc_Return s es : priced_nc_P (crepLang.Return es) s.
Proof.
  intros res s1 t ctxt l H Hne Hr. pose proof (crepSem.evaluate_clock _ _ _ _ H) as Fuel. crep_step H.
  destruct (OPT_MMAP (crepSem.eval s) es) as [ws|] eqn:Ees; [|injection H as <- _; congruence].
  injection H as <- <-.
  cbn [compile].
  destruct (compile_exps ctxt (vmax ctxt + 1) l es) as [p [les [ntmp nl]]] eqn:C.
  destruct Hr as (R1 & R2 & R3 & R4 & R5).
  assert (Hv : vmax ctxt < vmax ctxt + 1) by lia.
  destruct (priced_comp_exps_preserves_eval es s ws t ctxt (vmax ctxt + 1) l p les ntmp nl
              (conj Ees (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj C Hv))))))))
    as (ck & st & rateck & E & Hles & S1 & S2 & S3 & S4 & S5).
  destruct (compile_exps_out_rel _ _ _ _ _ _ _ _ C) as (_ & Le & _ & Len).
  set (ntmps := gen_temps ntmp (LENGTH les)).
  assert (Hlen : LENGTH ntmps = LENGTH les) by (unfold ntmps, gen_temps; apply LENGTH_GENLIST_c).
  assert (Hdist : ALL_DISTINCT ntmps).
  { unfold ntmps, gen_temps. apply ALL_DISTINCT_GENLIST. intros m1 m2 (_ & _ & Hm). lia. }
  assert (Hlenws : LENGTH les = LENGTH (MAP wlab_wloc ws)).
  { rewrite (opt_mmap_length_eq _ _ _ Hles). reflexivity. }
  assert (Hdl : distinct_lists ntmps (FLAT (MAP locals_touched les))).
  { apply distinct_lists_iff. intros x Hx Hx'.
    unfold ntmps, gen_temps in Hx. apply In_GENLIST_iff in Hx as (i & _ & ->).
    pose proof (proj1 (proj2 R5)) as Hmax.
    refine (_ (compile_exps_le_tmp_domain ctxt (vmax ctxt + 1) l es p les ntmp nl (ntmp + i)
                 (conj Hmax (conj C (conj Hv (conj _ (proj2 (MEM_In _ _) Hx'))))))).
    - intros [Hlt _]. lia.
    - intros k Hk. apply (var_hyp_of_evals s t ctxt l es ws); [|exact Ees|apply MEM_In, Hk].
      exact (conj R1 (conj R2 (conj R3 (conj R4 R5)))). }
  apply opt_mmap_eq_some in Hles.
  pose proof (loop_eval_nested_assign_distinct_eq les ntmps st (MAP wlab_wloc ws)
                (conj Hles (conj Hdl (conj Hdist Hlen)))) as EA.
  exists ck, (SOME (Result (MAP wlab_wloc ws))),
    (call_env [] (set_locals (alist_insert ntmps (MAP wlab_wloc ws) (locals st)) st)). split; [apply unchanged; [assumption|intro; cbn [resume need];lia]|].
  split.
  - rewrite (ev_nested_app _ _ _ _ E), (ev_nested_app _ _ _ _ EA).
    cbn [nested_seq]. rewrite ev_Seq. unfold_eval.
    rewrite get_vars_local_update_some_eq by (split; [exact Hdist|rewrite Hlen; exact Hlenws]).
    cbv beta iota. reflexivity.
  - split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
    split; [reflexivity|exact Logic.I].
Qed.

Lemma priced_nc_Assign s v e : priced_nc_P (crepLang.Assign v e) s.
Proof.
  intros res s1 t ctxt l H Hne Hr. pose proof (crepSem.evaluate_clock _ _ _ _ H) as Fuel. crep_step H.
  destruct (crepSem.eval s e) as [w|] eqn:Ee; [|injection H as <- _; congruence].
  destruct (FLOOKUP (crepSem.locals s) v) as [old|] eqn:Ev; [|injection H as <- _; congruence].
  injection H as <- <-.
  destruct Hr as (R1 & R2 & R3 & R4 & R5).
  destruct (proj2 (proj2 (proj2 R5)) v old Ev) as (n & Hn & Hnd & _).
  cbn [compile]. rewrite Hn.
  destruct (compile_exp ctxt (vmax ctxt + 1) l e) as [p [le [tmp nl]]] eqn:C.
  assert (Hv : vmax ctxt < vmax ctxt + 1) by lia.
  destruct (priced_comp_exp_preserves_eval s e w t ctxt (vmax ctxt + 1) l p le tmp nl
              (conj Ee (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj C Hv))))))))
    as (ck & st & rateck & E & Hle & S1 & S2 & S3 & S4 & S5).
  destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C) as (Ok & _ & El).
  exists ck, NONE, (set_var n (wlab_wloc w) st). split; [apply unchanged; [assumption|intro; cbn [resume need];lia]|].
  split.
  { rewrite (ev_nested_app _ _ _ _ E). cbn [nested_seq].
    rewrite ev_Seq, (ev_Assign _ _ _ _ Hle). cbv beta iota. apply ev_Skip. }
  split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
  split; [reflexivity|].
  apply locals_rel_update; [|exact Hn|exact Hnd].
  rewrite El in S5. exact (locals_back ctxt l _ _ _ p R5 Ok S5).
Qed.

Lemma priced_nc_StoreGlob s dst e : priced_nc_P (crepLang.StoreGlob dst e) s.
Proof.
  intros res s1 t ctxt l H Hne Hr. pose proof (crepSem.evaluate_clock _ _ _ _ H) as Fuel. crep_step H.
  destruct (crepSem.eval s e) as [w|] eqn:Ee; [|injection H as <- _; congruence].
  injection H as <- <-.
  destruct Hr as (R1 & R2 & R3 & R4 & R5).
  cbn [compile].
  destruct (compile_exp ctxt (vmax ctxt + 1) l e) as [p [le [tmp nl]]] eqn:C.
  assert (Hv : vmax ctxt < vmax ctxt + 1) by lia.
  destruct (priced_comp_exp_preserves_eval s e w t ctxt (vmax ctxt + 1) l p le tmp nl
              (conj Ee (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj C Hv))))))))
    as (ck & st & rateck & E & Hle & S1 & S2 & S3 & S4 & S5).
  destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C) as (Ok & _ & El).
  exists ck, NONE, (set_globals dst (wlab_wloc w) st). split; [apply unchanged; [assumption|intro; cbn [resume need];lia]|].
  split.
  { rewrite (ev_nested_app _ _ _ _ E). cbn [nested_seq].
    rewrite ev_Seq. unfold_eval. rewrite Hle. cbv beta iota. apply ev_Skip. }
  split; [exact S1|]. split; [exact S2|].
  split.
  { intros ad x Hx. cbn [crepSem.set_globals crepSem.globals set_globals globals] in *.
    rewrite FLOOKUP_UPDATE in Hx. rewrite FLOOKUP_UPDATE.
    destruct (decide _); [injection Hx as <-; reflexivity|].
    exact (S3 ad x Hx). }
  split; [exact S4|]. split; [reflexivity|].
  rewrite El in S5. exact (locals_back ctxt l _ _ _ p R5 Ok S5).
Qed.


End NCompile.
