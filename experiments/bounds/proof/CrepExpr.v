(** Quantitative adaptation of Galette crep_to_loopProof. See crep.py. *)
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
From Candidate Require Import CrepWeight.
Section PreservesEval.
Context {a : N} {ffi_t : Type}.
Implicit Types (s : crepSem.state a ffi_t) (t : loopSem.state a ffi_t).
Definition priced_pe_exp (e : crepLang.exp a) : Prop :=
  forall s v t ctxt tmp l p le ntmp nl,
    crepSem.eval s e = SOME v -> rels s t ctxt l ->
    compile_exp ctxt tmp l e = (p, (le, (ntmp, nl))) -> vmax ctxt < tmp ->
    exists ck st, ck = comparisons e /\ evaluate (nested_seq p, set_clock (clock t + ck) t) = (NONE, st) /\
      eval st le = SOME (wlab_wloc v) /\ rels s st ctxt nl.

Definition priced_pe_exps (es : list (crepLang.exp a)) : Prop :=
  forall s vs t ctxt tmp l p les ntmp nl,
    OPT_MMAP (crepSem.eval s) es = SOME vs -> rels s t ctxt l ->
    compile_exps ctxt tmp l es = (p, (les, (ntmp, nl))) -> vmax ctxt < tmp ->
    exists ck st, ck = countList es /\ evaluate (nested_seq p, set_clock (clock t + ck) t) = (NONE, st) /\
      OPT_MMAP (eval st) les = SOME (MAP wlab_wloc vs) /\ rels s st ctxt nl.

Lemma priced_pe_exps_of : forall es, Forall priced_pe_exp es -> priced_pe_exps es.
Proof.
  intros es HF; induction HF as [|e es He Hes IH];
    intros s vs t ctxt tmp l p les ntmp nl Hev Hr Hc Hv.
  - injection Hev as <-. injection Hc as <- <- <- <-.
    exists 0, t. split; [rewrite ?rateck, ?rateck1, ?rateck2; try reflexivity; cbn [comparisons]; lia|]. rewrite set_clock_add0. split; [cbn [nested_seq]; apply ev_Skip|].
    split; [reflexivity|exact Hr].
  - cbn [OPT_MMAP OPTION_BIND] in Hev.
    destruct (crepSem.eval s e) as [v|] eqn:Ee; [|discriminate]. cbn [OPTION_BIND] in Hev.
    destruct (OPT_MMAP (crepSem.eval s) es) as [vs'|] eqn:Ees; [|discriminate].
    injection Hev as <-.
    cbn [compile_exps] in Hc.
    destruct (compile_exp ctxt tmp l e) as [p1 [le1 [tmp1 l1]]] eqn:C1.
    destruct (compile_exps ctxt tmp1 l1 es) as [p2 [les2 [tmp2 l2]]] eqn:C2.
    injection Hc as <- <- <- <-.
    destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C1) as (Ok1 & Le1 & El1).
    destruct (compile_exps_out_rel _ _ _ _ _ _ _ _ C2) as (Ok2 & Le2 & El2 & _).
    destruct (He s v t ctxt tmp l p1 le1 tmp1 l1 Ee Hr C1 Hv) as (ck1 & st1 & rateck1 & E1 & Hle1 & Hr1).
    destruct (IH s vs' st1 ctxt tmp1 l1 p2 les2 tmp2 l2 Ees Hr1 C2 ltac:(lia))
      as (ck2 & st2 & rateck2 & E2 & Hles & Hr2).
    exists (ck1 + ck2), st2. split; [rewrite ?rateck, ?rateck1, ?rateck2; try reflexivity; cbn [comparisons]; lia|]. split; [exact (ev_combine _ _ _ _ _ _ _ E1 E2)|].
    split; [|exact Hr2].
    cbn [OPT_MMAP OPTION_BIND MAP].
    rewrite (keep_eval ctxt tmp l e p1 le1 tmp1 l1 p2 s t ck1 st1 ck2 st2 v (wlab_wloc v)
               C1 Ok2
               ltac:(intros k Hk; exact (proj1 (comp_exps_assigned_vars_tmp_bound _ _ _ _ _ _ _ _ k
                                                  (conj C2 (proj2 (MEM_In _ _) Hk)))))
               Ee Hr Hv E1 E2 Hle1).
    cbn [OPTION_BIND]. rewrite Hles. reflexivity.
Qed.

Lemma the_words_wlab (ws : list (panSem.word_lab a)) :
  the_words (MAP SOME (MAP wlab_wloc ws)) = SOME (MAP (fun w => match w with panSem.Word n => n end) ws).
Proof. induction ws as [|[w] ws IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

Lemma EVERY_word_lab (ws : list (panSem.word_lab a)) :
  EVERY (fun w => match w with panSem.Word _ => true end) ws = true.
Proof. induction ws as [|[w] ws IH]; [reflexivity|exact IH]. Qed.

Lemma priced_pe_all : forall e, priced_pe_exp e.
Proof.
  intros e; induction e as [w|vn|e IH|e IH|e IH|g|op es IH|op es IH|c e1 e2 IH1 IH2
                           |sh e1 e2 IH1 IH2| |] using crepProps.cexp_nested_ind;
    intros s v t ctxt tmp l p le ntmp nl He Hr Hc Hv; cbn [compile_exp] in Hc;
    try rewrite compile_exps_nested in Hc.
  - (* Const *)
    injection Hc as <- <- <- <-. cbn [crepSem.eval] in He. injection He as <-.
    exists 0, t. split; [rewrite ?rateck, ?rateck1, ?rateck2; try reflexivity; cbn [comparisons]; lia|]. rewrite set_clock_add0. split; [apply ev_Skip|]. split; [reflexivity|exact Hr].
  - (* Var *)
    injection Hc as <- <- <- <-. cbn [crepSem.eval] in He.
    exists 0, t. split; [rewrite ?rateck, ?rateck1, ?rateck2; try reflexivity; cbn [comparisons]; lia|]. rewrite set_clock_add0. split; [apply ev_Skip|]. split; [|exact Hr].
    destruct Hr as (_ & _ & _ & _ & (_ & _ & _ & Hl)).
    destruct (Hl vn v He) as (n & Hn & _ & Hlk).
    cbn [eval]. unfold find_var. rewrite Hn. exact Hlk.
  - (* Load *)
    destruct (compile_exp ctxt tmp l e) as [p1 [le1 [tmp1 l1]]] eqn:C1.
    injection Hc as <- <- <- <-. cbn [crepSem.eval] in He.
    destruct (crepSem.eval s e) as [[w]|] eqn:Ee; [|discriminate].
    destruct (IH s _ t ctxt tmp l p1 le1 tmp1 l1 Ee Hr C1 Hv) as (ck & st & rateck & E1 & Hle & Hr1).
    exists ck, st. split; [rewrite ?rateck, ?rateck1, ?rateck2; try reflexivity; cbn [comparisons]; lia|]. split; [exact E1|]. split; [|exact Hr1].
    cbn [eval]. rewrite Hle. cbn [wlab_wloc].
    unfold crepSem.mem_load, mem_load in *.
    destruct Hr1 as ((Hd & _) & Hm & _).
    destruct (classical_dec (w IN crepSem.memaddrs s)) as [Hin|]; [|discriminate].
    injection He as <-. rewrite <- Hd.
    destruct (classical_dec (w IN crepSem.memaddrs s)) as [_|]; [|contradiction].
    rewrite (Hm w Hin). reflexivity.
  - (* Load32 *)
    destruct (compile_exp ctxt tmp l e) as [p1 [le1 [tmp1 l1]]] eqn:C1.
    injection Hc as <- <- <- <-. cbn [crepSem.eval] in He.
    destruct (crepSem.eval s e) as [[w]|] eqn:Ee; [|discriminate].
    destruct (panSem.mem_load_32 _ _ _ w) as [x|] eqn:Em; [|discriminate]. injection He as <-.
    destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C1) as (Ok1 & Le1 & El1).
    destruct (IH s _ t ctxt tmp l p1 le1 tmp1 l1 Ee Hr C1 Hv) as (ck & st & rateck & E1 & Hle & Hr1).
    assert (Hm32 : mem_load_32 (memory st) (mdomain st) (be st) w = SOME x).
    { destruct Hr1 as ((Hd & _ & _ & Hbe & _) & Hm & _). rewrite <- Hd, <- Hbe.
      exact (mem_load_32_rel _ _ _ _ _ _ Hm Em). }
    exists ck, (set_var tmp1 (Word (w2w x)) (set_var tmp1 (Word w) st)). split; [rewrite ?rateck, ?rateck1, ?rateck2; try reflexivity; cbn [comparisons]; lia|].
    split; [rewrite (ev_nested_app _ _ _ _ E1); exact (ev_Load32_tail _ _ _ _ _ Hle Hm32)|].
    split.
    + cbn [eval set_var set_locals locals]. rewrite lookup_insert.
      destruct (decide (tmp1 = tmp1)); [reflexivity|congruence].
    + apply rels_set_var2; [exact Hr1|lia].
  - (* LoadByte *)
    destruct (compile_exp ctxt tmp l e) as [p1 [le1 [tmp1 l1]]] eqn:C1.
    injection Hc as <- <- <- <-. cbn [crepSem.eval] in He.
    destruct (crepSem.eval s e) as [[w]|] eqn:Ee; [|discriminate].
    destruct (panSem.mem_load_byte _ _ _ w) as [x|] eqn:Em; [|discriminate]. injection He as <-.
    destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C1) as (Ok1 & Le1 & El1).
    destruct (IH s _ t ctxt tmp l p1 le1 tmp1 l1 Ee Hr C1 Hv) as (ck & st & rateck & E1 & Hle & Hr1).
    assert (Hm8 : mem_load_byte_aux (memory st) (mdomain st) (be st) w = SOME x).
    { destruct Hr1 as ((Hd & _ & _ & Hbe & _) & Hm & _). rewrite <- Hd, <- Hbe.
      exact (mem_load_byte_rel _ _ _ _ _ _ Hm Em). }
    exists ck, (set_var tmp1 (Word (w2w x)) (set_var tmp1 (Word w) st)). split; [rewrite ?rateck, ?rateck1, ?rateck2; try reflexivity; cbn [comparisons]; lia|].
    split; [rewrite (ev_nested_app _ _ _ _ E1); exact (ev_LoadByte_tail _ _ _ _ _ Hle Hm8)|].
    split.
    + cbn [eval set_var set_locals locals]. rewrite lookup_insert.
      destruct (decide (tmp1 = tmp1)); [reflexivity|congruence].
    + apply rels_set_var2; [exact Hr1|lia].
  - (* LoadGlob *)
    injection Hc as <- <- <- <-. cbn [crepSem.eval] in He.
    exists 0, t. split; [rewrite ?rateck, ?rateck1, ?rateck2; try reflexivity; cbn [comparisons]; lia|]. rewrite set_clock_add0. split; [apply ev_Skip|]. split; [|exact Hr].
    destruct Hr as (_ & _ & Hg & _). exact (Hg g v He).
  - (* Op *)
    destruct (compile_exps ctxt tmp l es) as [p1 [les1 [tmp1 l1]]] eqn:C1.
    injection Hc as <- <- <- <-. cbn [crepSem.eval] in He.
    destruct (OPT_MMAP (crepSem.eval s) es) as [ws|] eqn:Ees; [|discriminate].
    rewrite EVERY_word_lab in He.
    destruct (priced_pe_exps_of es IH s ws t ctxt tmp l p1 les1 tmp1 l1 Ees Hr C1 Hv)
      as (ck & st & rateck & E1 & Hles & Hr1).
    exists ck, st. split; [rewrite ?rateck, ?rateck1, ?rateck2; try reflexivity; cbn [comparisons]; lia|]. split; [exact E1|]. split; [|exact Hr1].
    cbn [eval]. apply opt_mmap_eq_some in Hles. rewrite Hles, the_words_wlab.
    destruct (wordLang.word_op op _) as [x|]; [|discriminate]. injection He as <-. reflexivity.
  - (* Crepop *)
    destruct (compile_exps ctxt tmp l es) as [p1 [les1 [tmp1 l1]]] eqn:C1.
    cbn [crepSem.eval] in He.
    destruct (OPT_MMAP (crepSem.eval s) es) as [ws|] eqn:Ees; [|discriminate].
    rewrite EVERY_word_lab in He.
    destruct op.
    destruct ws as [|[w1] [|[w2] [|]]]; cbn in He; try discriminate.
    injection He as <-.
    destruct (compile_exps_out_rel _ _ _ _ _ _ _ _ C1) as (Ok1 & Le1 & El1 & Len1).
    pose proof (opt_mmap_length_eq _ _ _ Ees) as Lenes.
    destruct (priced_pe_exps_of es IH s _ t ctxt tmp l p1 les1 tmp1 l1 Ees Hr C1 Hv)
      as (ck & st1 & rateck & E1 & Hles & Hr1).
    destruct les1 as [|le1 [|le2 [|]]]; cbn in Len1, Lenes; try lia.
    cbn [OPT_MMAP OPTION_BIND MAP wlab_wloc] in Hles.
    destruct (eval st1 le1) as [x1|] eqn:Hl1; [|discriminate]. cbn [OPTION_BIND] in Hles.
    destruct (eval st1 le2) as [x2|] eqn:Hl2; [|discriminate]. cbn [OPTION_BIND] in Hles.
    injection Hles as -> ->.
    assert (Hmax : ctxt_max (vmax ctxt) (vars ctxt)) by apply Hr.
    assert (Htouch : forall k, In k (locals_touched le2) -> k < tmp1).
    { intros k Hk.
      refine (proj1 (compile_exps_le_tmp_domain ctxt tmp l es p1 [le1; le2] tmp1 l1 k
                (conj Hmax (conj C1 (conj Hv (conj _ _)))))).
      - intros k' Hk'. apply (var_hyp_of_evals s t ctxt l es _ Hr Ees). apply MEM_In, Hk'.
      - apply MEM_In. cbn [MAP FLAT]. apply in_app_iff; right; apply in_app_iff; left; exact Hk. }
    assert (Hl2' : eval (set_var tmp1 (Word w1) st1) le2 = SOME (Word w2)).
    { rewrite <- Hl2. symmetry. apply locals_touched_eq_eval_eq.
      repeat split; try reflexivity. intros k Hk. apply MEM_In, Htouch in Hk.
      cbn [set_var set_locals locals]. rewrite lookup_insert.
      destruct (decide (k = tmp1)); [lia|reflexivity]. }
    cbn [compile_crepop LENGTH] in Hc. change (N.succ (N.succ 0)) with 2 in Hc.
    assert (Hdom1 : forall k, domain l1 k -> domain (locals st1) k).
    { intros k Hk. destruct Hr1 as (_ & _ & _ & _ & (_ & _ & Hs & _)). exact (Hs k Hk). }
    destruct (decide (target ctxt = ARMv7)); injection Hc as <- <- <- <-;
      (eexists ck, _; split; [exact rateck|]; split;
       [rewrite (ev_nested_app _ _ _ _ E1); apply ev_mul_tail; [exact Hl1|exact Hl2'|lia]|]);
      (split;
       [cbn [eval set_var set_locals locals]; rewrite lookup_insert;
        (destruct (decide _) as [_|]; [|congruence]); reflexivity|]);
      (apply (rels_set_locals s st1 ctxt l1); [exact Hr1|]);
      (apply (locals_rel_mono ctxt l1 _ _ (locals st1)); [apply Hr1| | |]).
    + intros k Hk. rewrite domain_insert in Hk. cbn [set_var set_locals locals]. rewrite !domain_insert.
      destruct Hk as [->|Hk]; [left; reflexivity|].
      rewrite domain_list_insert in Hk. unfold is_true in Hk. rewrite MEM_In, In_GENLIST_iff in Hk.
      destruct Hk as [[i [Hi ->]]|Hk]; [|right; right; right; right; exact (Hdom1 k Hk)].
      replace (tmp1 + 2 + 1 - tmp1) with 3 in Hi by lia.
      assert (Hi3 : i = 0 \/ i = 1 \/ i = 2) by lia; lia.
    + intros k Hk. assert (k < tmp1) by lia. cbn [set_var set_locals locals]. rewrite !lookup_insert.
      repeat (destruct (decide _); [lia|]). reflexivity.
    + intros k Hk. rewrite domain_insert, domain_list_insert. right; right; exact Hk.
    + intros k Hk. rewrite domain_insert in Hk. cbn [set_var set_locals locals]. rewrite !domain_insert.
      destruct Hk as [->|Hk]; [left; reflexivity|].
      rewrite domain_list_insert in Hk. unfold is_true in Hk. rewrite MEM_In, In_GENLIST_iff in Hk.
      destruct Hk as [[i [Hi ->]]|Hk]; [|right; right; right; right; exact (Hdom1 k Hk)].
      replace (tmp1 + 2 - tmp1) with 2 in Hi by lia.
      assert (Hi2 : i = 0 \/ i = 1) by lia; lia.
    + intros k Hk. assert (k < tmp1) by lia. cbn [set_var set_locals locals]. rewrite !lookup_insert.
      repeat (destruct (decide _); [lia|]). reflexivity.
    + intros k Hk. rewrite domain_insert, domain_list_insert. right; right; exact Hk.
  - (* Cmp *)
    destruct (compile_exp ctxt tmp l e1) as [p1 [le1 [tmp1 l1]]] eqn:C1.
    destruct (compile_exp ctxt tmp1 l1 e2) as [p2 [le2 [tmp2 l2]]] eqn:C2.
    injection Hc as <- <- <- <-. cbn [crepSem.eval] in He.
    destruct (crepSem.eval s e1) as [[w1]|] eqn:Ee1; [|discriminate].
    destruct (crepSem.eval s e2) as [[w2]|] eqn:Ee2; [|discriminate].
    injection He as <-.
    destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C1) as (Ok1 & Le1 & El1).
    destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C2) as (Ok2 & Le2 & El2).
    destruct (IH1 s _ t ctxt tmp l p1 le1 tmp1 l1 Ee1 Hr C1 Hv) as (ck1 & st1 & rateck1 & E1 & Hle1 & Hr1).
    destruct (IH2 s _ st1 ctxt tmp1 l1 p2 le2 tmp2 l2 Ee2 Hr1 C2 ltac:(lia))
      as (ck2 & st2 & rateck2 & E2 & Hle2 & Hr2).
    pose proof (keep_eval ctxt tmp l e1 p1 le1 tmp1 l1 p2 s t ck1 st1 ck2 st2 _ _ C1 Ok2
                  ltac:(intros k Hk; exact (proj1 (comp_exp_assigned_vars_tmp_bound _ _ _ _ _ _ _ _ k
                                                     (conj C2 (proj2 (MEM_In _ _) Hk)))))
                  Ee1 Hr Hv E1 E2 Hle1) as Hle1'.
    cbn [wlab_wloc] in Hle1', Hle2.
    assert (Hnt : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
    pose proof (evaluate_add_clock_eq _ _ _ _ 1 (conj E2 Hnt)) as E2'.
    rewrite set_clock_set_clock in E2'. cbn [clock set_clock] in E2'.
    rewrite <- N.add_assoc in E2'.
    pose proof (ev_combine _ _ _ _ _ _ _ E1 E2') as E12.
    assert (Hmax : ctxt_max (vmax ctxt) (vars ctxt)) by apply Hr1.
    assert (Htouch : forall k, In k (locals_touched le2) -> k < tmp2).
    { intros k Hk. assert (Hv1 : vmax ctxt < tmp1) by lia.
      refine (proj1 (compile_exp_le_tmp_domain ctxt tmp1 l1 e2 p2 le2 tmp2 l2 k
                (conj Hmax (conj C2 (conj Hv1 (conj _ (proj2 (MEM_In _ _) Hk))))))).
      intros k' Hk'. apply (var_hyp_of_eval s st1 ctxt l1 e2 _ Hr1 Ee2). apply MEM_In, Hk'. }
    set (st2' := set_clock (clock st2 + 1) st2) in *.
    assert (Hl1 : eval st2' le1 = SOME (Word w1)) by (unfold st2'; rewrite eval_set_clock; exact Hle1').
    assert (Hl2 : eval (set_var (tmp2 + 1) (Word w1) st2') le2 = SOME (Word w2)).
    { rewrite <- Hle2. symmetry. apply locals_touched_eq_eval_eq.
      repeat split; try reflexivity. intros k Hk. apply MEM_In, Htouch in Hk.
      cbn [st2' set_var set_locals set_clock locals]. rewrite lookup_insert.
      destruct (decide (k = tmp2 + 1)); [lia|reflexivity]. }
    assert (Hcs : forall k, domain l2 k -> domain (locals st2') k).
    { intros k Hk. destruct Hr2 as (_ & _ & _ & _ & (_ & _ & Hs & _)). apply Hs. exact Hk. }
    destruct (ev_cmp_tail st2' c (tmp2 + 1) (tmp2 + 2) le1 le2 w1 w2 l2 Hl1 Hl2 ltac:(lia) Hcs
                ltac:(unfold st2'; cbn [clock set_clock]; lia)) as (st & Et & Hck & Hst & Hlo).
    exists (ck1 + (ck2 + 1)), st. split; [rewrite ?rateck, ?rateck1, ?rateck2; try reflexivity; cbn [comparisons]; lia|]. split.
    { unfold prog_if. rewrite app_assoc, (ev_nested_app _ _ _ _ E12). exact Et. }
    split.
    + cbn [eval]. rewrite Hlo, lookup_inter_alt.
      destruct (decide _) as [_|Hn].
      * rewrite lookup_insert. destruct (decide _); [reflexivity|congruence].
      * exfalso; apply Hn. cbn [list_insert]. rewrite !domain_insert. right; left; reflexivity.
    + apply (rels_upd s st2 st ctxt l2).
      * exact Hr2.
      * rewrite Hck. unfold st2'. cbn [clock set_clock]. lia.
      * rewrite Hst at 1. unfold st2'. reflexivity.
      * destruct Hr2 as (_ & _ & _ & _ & (Hd & Hm & Hs & Hl)).
        split; [exact Hd|]. split; [exact Hm|]. split.
        -- intros k Hk. unfold pred_set.IN in *. rewrite Hlo, domain_inter. split; [|exact Hk].
           cbn [list_insert] in Hk. rewrite !domain_insert in Hk. rewrite !domain_insert.
           destruct Hk as [->|[->|Hk]]; [right; left; reflexivity|left; reflexivity|].
           right; right; right. exact (Hs k Hk).
        -- intros vn x Hx. destruct (Hl vn x Hx) as (k & Hk & Hkd & Hlk).
           exists k. split; [exact Hk|]. specialize (Hm _ _ Hk).
           split.
           ++ unfold pred_set.IN in *. cbn [list_insert]. rewrite !domain_insert. right; right; exact Hkd.
           ++ rewrite Hlo, lookup_inter_alt. destruct (decide _) as [_|Hn].
              ** rewrite !lookup_insert.
                 repeat (destruct (decide _); [lia|]). exact Hlk.
              ** exfalso; apply Hn. cbn [list_insert]. rewrite !domain_insert. right; right; exact Hkd.
  - (* Shift *)
    destruct (compile_exp ctxt tmp l e1) as [p1 [le1 [tmp1 l1]]] eqn:C1.
    destruct (compile_exp ctxt tmp1 l1 e2) as [p2 [le2 [tmp2 l2]]] eqn:C2.
    injection Hc as <- <- <- <-. cbn [crepSem.eval] in He.
    destruct (crepSem.eval s e1) as [[w1]|] eqn:Ee1; [|discriminate].
    destruct (crepSem.eval s e2) as [[w2]|] eqn:Ee2; [|discriminate].
    destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C1) as (Ok1 & Le1 & El1).
    destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C2) as (Ok2 & Le2 & El2).
    destruct (IH1 s _ t ctxt tmp l p1 le1 tmp1 l1 Ee1 Hr C1 Hv) as (ck1 & st1 & rateck1 & E1 & Hle1 & Hr1).
    destruct (IH2 s _ st1 ctxt tmp1 l1 p2 le2 tmp2 l2 Ee2 Hr1 C2 ltac:(lia))
      as (ck2 & st2 & rateck2 & E2 & Hle2 & Hr2).
    pose proof (keep_eval ctxt tmp l e1 p1 le1 tmp1 l1 p2 s t ck1 st1 ck2 st2 _ _ C1 Ok2
                  ltac:(intros k Hk; exact (proj1 (comp_exp_assigned_vars_tmp_bound _ _ _ _ _ _ _ _ k
                                                     (conj C2 (proj2 (MEM_In _ _) Hk)))))
                  Ee1 Hr Hv E1 E2 Hle1) as Hle1'.
    exists (ck1 + ck2), st2. split; [rewrite ?rateck, ?rateck1, ?rateck2; try reflexivity; cbn [comparisons]; lia|]. split; [exact (ev_combine _ _ _ _ _ _ _ E1 E2)|].
    split; [|exact Hr2].
    cbn [eval]. rewrite Hle1', Hle2. cbn [wlab_wloc].
    destruct (wordLang.word_sh sh w1 (w2n w2)) as [x|]; [|discriminate].
    injection He as <-. reflexivity.
  - (* BaseAddr *)
    injection Hc as <- <- <- <-. cbn [crepSem.eval] in He. injection He as <-.
    exists 0, t. split; [rewrite ?rateck, ?rateck1, ?rateck2; try reflexivity; cbn [comparisons]; lia|]. rewrite set_clock_add0. split; [apply ev_Skip|]. split; [|exact Hr].
    cbn [eval]. destruct Hr as ((_ & _ & _ & _ & _ & Hb & _) & _). rewrite Hb. reflexivity.
  - (* TopAddr *)
    injection Hc as <- <- <- <-. cbn [crepSem.eval] in He. injection He as <-.
    exists 0, t. split; [rewrite ?rateck, ?rateck1, ?rateck2; try reflexivity; cbn [comparisons]; lia|]. rewrite set_clock_add0. split; [apply ev_Skip|]. split; [|exact Hr].
    cbn [eval]. destruct Hr as ((_ & _ & _ & _ & _ & _ & Hb) & _). rewrite Hb. reflexivity.
Qed.

End PreservesEval.
