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

Lemma priced_two_exps s t ctxt l (dst src : crepLang.exp a) p le tmp l1 p' le' tmp' l2 v1 v2 :
  rels s t ctxt l ->
  compile_exp ctxt (vmax ctxt + 1) l dst = (p, (le, (tmp, l1))) ->
  compile_exp ctxt tmp l1 src = (p', (le', (tmp', l2))) ->
  crepSem.eval s dst = SOME v1 -> crepSem.eval s src = SOME v2 ->
  exists ck st, ck = comparisons dst + comparisons src /\ evaluate (nested_seq (p ++ p'), set_clock (clock t + ck) t) = (NONE, st) /\
    eval st le = SOME (wlab_wloc v1) /\ eval st le' = SOME (wlab_wloc v2) /\
    rels s st ctxt l /\
    (forall k, In k (locals_touched le) -> k < tmp) /\
    (forall k, In k (locals_touched le') -> k < tmp') /\
    vmax ctxt < tmp /\ tmp <= tmp'.
Proof.
  intros Hr C1 C2 E1 E2.
  assert (Hv : vmax ctxt < vmax ctxt + 1) by lia.
  destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C1) as (Ok1 & Le1 & El1).
  destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C2) as (Ok2 & Le2 & El2).
  destruct (priced_pe_all dst s v1 t ctxt (vmax ctxt + 1) l p le tmp l1 E1 Hr C1 Hv)
    as (ck1 & st1 & rateck1 & T1 & Hle1 & Hr1).
  assert (Hv1 : vmax ctxt < tmp) by lia.
  destruct (priced_pe_all src s v2 st1 ctxt tmp l1 p' le' tmp' l2 E2 Hr1 C2 Hv1)
    as (ck2 & st2 & rateck2 & T2 & Hle2 & Hr2).
  pose proof (keep_eval ctxt (vmax ctxt + 1) l dst p le tmp l1 p' s t ck1 st1 ck2 st2 _ _ C1 Ok2
                (fun k Hk => proj1 (comp_exp_assigned_vars_tmp_bound _ _ _ _ _ _ _ _ k
                                     (conj C2 (proj2 (MEM_In _ _) Hk))))
                E1 Hr Hv T1 T2 Hle1) as Hle1'.
  exists (ck1 + ck2), st2. split;[lia|]. split; [exact (ev_combine _ _ _ _ _ _ _ T1 T2)|].
  split; [exact Hle1'|]. split; [exact Hle2|].
  split.
  { destruct Hr2 as (S1 & S2 & S3 & S4 & S5). split; [exact S1|]. split; [exact S2|].
    split; [exact S3|]. split; [exact S4|].
    assert (Ok : comp_syntax_ok l (nested_seq (p ++ p')))
      by (apply comp_syn_ok_nested_seq; split; [exact Ok1|rewrite <- El1; exact Ok2]).
    apply (locals_back ctxt l _ (locals t) _ (p ++ p')); [apply Hr|exact Ok|].
    rewrite cut_sets_nested_seq, <- El1, <- El2. exact S5. }
  split; [exact (touched_lt s t ctxt l dst p le tmp l1 v1 _ Hr C1 E1 Hv)|].
  split; [exact (touched_lt s st1 ctxt l1 src p' le' tmp' l2 v2 _ Hr1 C2 E2 Hv1)|].
  split; lia.
Qed.

Lemma priced_nc_Store s dst src : priced_nc_P (crepLang.Store dst src) s.
Proof.
  intros res s1 t ctxt l H Hne Hr. pose proof (crepSem.evaluate_clock _ _ _ _ H) as Fuel. crep_step H.
  destruct (crepSem.eval s dst) as [[adr]|] eqn:Ed; [|injection H as <- _; congruence].
  destruct (crepSem.eval s src) as [w|] eqn:Es; [|injection H as <- _; congruence].
  unfold panSem.mem_store in H.
  destruct (classical_dec (adr IN crepSem.memaddrs s)) as [Hin|]; [|injection H as <- _; congruence].
  injection H as <- <-.
  cbn [compile].
  destruct (compile_exp ctxt (vmax ctxt + 1) l dst) as [p [le [tmp l1]]] eqn:C1.
  destruct (compile_exp ctxt tmp l1 src) as [p' [le' [tmp' l2]]] eqn:C2.
  destruct (priced_two_exps s t ctxt l dst src p le tmp l1 p' le' tmp' l2 _ _ Hr C1 C2 Ed Es)
    as (ck & st & rateck & T & Hle & Hle' & Hrs & Ht1 & Ht2 & Hv & Htt).
  exists ck, NONE,
    (set_memory ((adr =+ wlab_wloc w) (memory st)) (set_var tmp' (wlab_wloc w) st)). split; [apply unchanged; [assumption|intro; cbn [resume need];lia]|].
  destruct Hrs as (S1 & S2 & S3 & S4 & S5).
  split.
  { rewrite app_assoc.
    rewrite (ev_nested_app _ _ _ _ T). cbn [nested_seq].
    rewrite ev_Seq, (ev_Assign _ _ _ _ Hle'). cbv beta iota.
    rewrite ev_Seq. unfold_eval.
    rewrite eval_set_var_notin by (intros k Hk; specialize (Ht1 k Hk); lia).
    rewrite Hle. cbn [set_var set_locals locals]. rewrite lookup_insert.
    destruct (decide (tmp' = tmp')) as [_|]; [|congruence]. cbv beta iota.
    cbn [wlab_wloc]. unfold mem_store. cbn [set_var set_locals mdomain]. rewrite <- (proj1 S1).
    destruct (classical_dec (adr IN crepSem.memaddrs s)) as [_|]; [|contradiction].
    cbv beta iota. rewrite ev_Skip. reflexivity. }
  split; [exact S1|]. split.
  { intros ad Had. cbn [crepSem.set_memory crepSem.memory memory set_memory crepSem.memaddrs] in *.
    unfold UPDATE. destruct (decide _); [reflexivity|apply S2; exact Had]. }
  split; [exact S3|]. split; [exact S4|]. split; [reflexivity|].
  apply locals_rel_insert_gt_vmax. split; [exact S5|lia].
Qed.

Lemma priced_nc_Store32 s dst src : priced_nc_P (crepLang.Store32 dst src) s.
Proof.
  intros res s1 t ctxt l H Hne Hr. pose proof (crepSem.evaluate_clock _ _ _ _ H) as Fuel. crep_step H.
  destruct (crepSem.eval s dst) as [[adr]|] eqn:Ed; [|injection H as <- _; congruence].
  destruct (crepSem.eval s src) as [[w]|] eqn:Es; [|injection H as <- _; congruence].
  destruct (panSem.mem_store_32 _ _ _ adr (w2w w)) as [m|] eqn:Em; [|injection H as <- _; congruence].
  injection H as <- <-.
  cbn [compile].
  destruct (compile_exp ctxt (vmax ctxt + 1) l dst) as [p [le [tmp l1]]] eqn:C1.
  destruct (compile_exp ctxt tmp l1 src) as [p' [le' [tmp' l2]]] eqn:C2.
  destruct (priced_two_exps s t ctxt l dst src p le tmp l1 p' le' tmp' l2 _ _ Hr C1 C2 Ed Es)
    as (ck & st & rateck & T & Hle & Hle' & Hrs & Ht1 & Ht2 & Hv & Htt).
  destruct Hrs as (S1 & S2 & S3 & S4 & S5).
  assert (Em' : panSem.mem_store_32 (crepSem.memory s) (mdomain st) (be st) adr (w2w w) = SOME m)
    by (rewrite <- (proj1 S1), <- (proj1 (proj2 (proj2 (proj2 S1)))); exact Em).
  rewrite <- (proj1 S1) in Em'.
  destruct (mem_store_32_rel _ _ _ _ _ _ _ S2 Em) as (tm & Etm & Hmr).
  exists ck, NONE,
    (set_memory tm (set_var (tmp' + 1) (Word w) (set_var tmp' (Word adr) st))). split; [apply unchanged; [assumption|intro; cbn [resume need];lia]|].
  split.
  { rewrite app_assoc.
    rewrite (ev_nested_app _ _ _ _ T). cbn [nested_seq].
    rewrite ev_Seq, (ev_Assign _ _ _ _ Hle). cbv beta iota.
    rewrite ev_Seq, (ev_Assign _ _ _ (wlab_wloc (panSem.Word w))).
    2: { rewrite eval_set_var_notin by (intros k Hk; specialize (Ht2 k Hk); lia). exact Hle'. }
    cbv beta iota. rewrite ev_Seq. unfold_eval.
    cbn [set_var set_locals locals memory mdomain be wlab_wloc].
    rewrite (lookup_insert (tmp' + 1) _ _ tmp'), (lookup_insert tmp' _ _ tmp').
    destruct (decide (tmp' = tmp' + 1)) as [|_]; [lia|].
    destruct (decide (tmp' = tmp')) as [_|]; [|congruence].
    rewrite (lookup_insert (tmp' + 1) _ _ (tmp' + 1)).
    destruct (decide (tmp' + 1 = tmp' + 1)) as [_|]; [|congruence]. cbv beta iota.
    rewrite <- (proj1 S1), <- (proj1 (proj2 (proj2 (proj2 S1)))), Etm.
    cbv beta iota. rewrite ev_Skip. reflexivity. }
  split; [exact S1|]. split; [exact Hmr|].
  split; [exact S3|]. split; [exact S4|]. split; [reflexivity|].
  apply locals_rel_insert_gt_vmax. split; [|lia].
  apply locals_rel_insert_gt_vmax. split; [exact S5|lia].
Qed.

Lemma priced_nc_StoreByte s dst src : priced_nc_P (crepLang.StoreByte dst src) s.
Proof.
  intros res s1 t ctxt l H Hne Hr. pose proof (crepSem.evaluate_clock _ _ _ _ H) as Fuel. crep_step H.
  destruct (crepSem.eval s dst) as [[adr]|] eqn:Ed; [|injection H as <- _; congruence].
  destruct (crepSem.eval s src) as [[w]|] eqn:Es; [|injection H as <- _; congruence].
  destruct (panSem.mem_store_byte _ _ _ adr (w2w w)) as [m|] eqn:Em; [|injection H as <- _; congruence].
  injection H as <- <-.
  cbn [compile].
  destruct (compile_exp ctxt (vmax ctxt + 1) l dst) as [p [le [tmp l1]]] eqn:C1.
  destruct (compile_exp ctxt tmp l1 src) as [p' [le' [tmp' l2]]] eqn:C2.
  destruct (priced_two_exps s t ctxt l dst src p le tmp l1 p' le' tmp' l2 _ _ Hr C1 C2 Ed Es)
    as (ck & st & rateck & T & Hle & Hle' & Hrs & Ht1 & Ht2 & Hv & Htt).
  destruct Hrs as (S1 & S2 & S3 & S4 & S5).
  assert (Em' : panSem.mem_store_byte (crepSem.memory s) (mdomain st) (be st) adr (w2w w) = SOME m)
    by (rewrite <- (proj1 S1), <- (proj1 (proj2 (proj2 (proj2 S1)))); exact Em).
  rewrite <- (proj1 S1) in Em'.
  destruct (mem_store_byte_rel _ _ _ _ _ _ _ S2 Em) as (tm & Etm & Hmr).
  exists ck, NONE,
    (set_memory tm (set_var (tmp' + 1) (Word w) (set_var tmp' (Word adr) st))). split; [apply unchanged; [assumption|intro; cbn [resume need];lia]|].
  split.
  { rewrite app_assoc.
    rewrite (ev_nested_app _ _ _ _ T). cbn [nested_seq].
    rewrite ev_Seq, (ev_Assign _ _ _ _ Hle). cbv beta iota.
    rewrite ev_Seq, (ev_Assign _ _ _ (wlab_wloc (panSem.Word w))).
    2: { rewrite eval_set_var_notin by (intros k Hk; specialize (Ht2 k Hk); lia). exact Hle'. }
    cbv beta iota. rewrite ev_Seq. unfold_eval.
    cbn [set_var set_locals locals memory mdomain be wlab_wloc].
    rewrite (lookup_insert (tmp' + 1) _ _ tmp'), (lookup_insert tmp' _ _ tmp').
    destruct (decide (tmp' = tmp' + 1)) as [|_]; [lia|].
    destruct (decide (tmp' = tmp')) as [_|]; [|congruence].
    rewrite (lookup_insert (tmp' + 1) _ _ (tmp' + 1)).
    destruct (decide (tmp' + 1 = tmp' + 1)) as [_|]; [|congruence]. cbv beta iota.
    rewrite <- (proj1 S1), <- (proj1 (proj2 (proj2 (proj2 S1)))), Etm.
    cbv beta iota. rewrite ev_Skip. reflexivity. }
  split; [exact S1|]. split; [exact Hmr|].
  split; [exact S3|]. split; [exact S4|]. split; [reflexivity|].
  apply locals_rel_insert_gt_vmax. split; [|lia].
  apply locals_rel_insert_gt_vmax. split; [exact S5|lia].
Qed.

Lemma priced_nc_ShMem s op v ad : priced_nc_P (crepLang.ShMem op v ad) s.
Proof.
  intros res s1 t ctxt l H Hne Hr. pose proof (crepSem.evaluate_clock _ _ _ _ H) as Fuel. crep_step H.
  destruct (crepSem.eval s ad) as [[addr]|] eqn:Ea; [|injection H as <- _; congruence].
  destruct (FLOOKUP (crepSem.locals s) v) as [[x]|] eqn:Ev;
    [|destruct (is_load op); injection H as <- _; congruence].
  assert (H' : crepSem.sh_mem_op op v addr s = (res, s1)) by (destruct (is_load op); exact H).
  clear H.
  destruct Hr as (R1 & R2 & R3 & R4 & R5).
  destruct (proj2 (proj2 (proj2 R5)) v _ Ev) as (n & Hn & Hnd & _).
  cbn [compile]. rewrite Hn.
  destruct (compile_exp ctxt (vmax ctxt + 1) l ad) as [p [le [tmp nl]]] eqn:C.
  assert (Hv : vmax ctxt < vmax ctxt + 1) by lia.
  destruct (priced_comp_exp_preserves_eval s ad _ t ctxt (vmax ctxt + 1) l p le tmp nl
              (conj Ea (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj C Hv))))))))
    as (ck & st & rateck & E & Hle & S1 & S2 & S3 & S4 & S5).
  destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C) as (Ok & _ & El).
  rewrite El in S5. pose proof (locals_back ctxt l _ _ _ p R5 Ok S5) as Hl'.
  pose proof (lookup_of_locals_rel ctxt l _ _ v _ n Hl' Ev Hn) as Hln. cbn [wlab_wloc] in Hln, Hle.
  assert (Hsh : sh_mdomain st = crepSem.sh_memaddrs s) by (symmetry; apply S1).
  assert (Hff : ffi st = crepSem.ffi s) by (symmetry; apply S1).
  assert (Hev : forall q, evaluate (nested_seq (p ++ [ShMem op n le]), set_clock (clock t + ck) t) = q ->
                  evaluate (Seq (ShMem op n le) Skip, st) = q)
    by (intros q Hq; rewrite (ev_nested_app _ _ _ _ E) in Hq; exact Hq).
  destruct op; cbn [crepSem.sh_mem_op] in H'; unfold crepSem.sh_mem_load, crepSem.sh_mem_store in H';
    rewrite ?Ev in H'; cbv beta iota in H';
    repeat match type of H' with
           | context [match ?c with _ => _ end] => let Ec := fresh "Ec" in destruct c eqn:Ec;
               cbv beta iota in H'
           | context [if ?c then _ else _] => let Ec := fresh "Ec" in destruct c eqn:Ec;
               cbv beta iota in H'
           end;
    try (injection H' as <- _; congruence);
    injection H' as <- <-;
    (eexists ck, _, _; split; [apply unchanged; [assumption|intro; cbn [resume need];lia]|]; split;
     [ rewrite (ev_nested_app _ _ _ _ E); cbn [nested_seq]; rewrite ev_Seq; unfold_eval;
       rewrite Hle; cbv beta iota; rewrite Hln; cbn [is_load]; cbv beta iota;
       cbn [sh_mem_op]; unfold sh_mem_load, sh_mem_store; rewrite ?Hln; cbv beta iota;
       rewrite ?Hsh, ?Hff;
       repeat match goal with
              | Ec : ?c = _ |- context [?c] => rewrite Ec
              end;
       cbv beta iota; rewrite ?ev_Skip; reflexivity
     | ]);
    (split; [srel S1|]); (split; [exact S2|]); (split; [exact S3|]); (split; [exact S4|]);
    (split; [reflexivity|]); cbn [nc_post]; try exact Logic.I;
    try (match goal with |- context[crepSem.set_var _ ?wv _] => exact (crep_to_loopProof.locals_rel_update _ _ _ _ _ _ wv Hl' Hn Hnd) end);
    exact Hl'.
Qed.

Lemma priced_nc_Primitive s lhss pop rhss : priced_nc_P (crepLang.Primitive lhss pop rhss) s.
Proof.
  intros res s1 t ctxt l H Hne Hr. pose proof (crepSem.evaluate_clock _ _ _ _ H) as Fuel. crep_step H.
  destruct (OPT_MMAP (FLOOKUP (crepSem.locals s)) rhss) as [ws|] eqn:Er;
    [|injection H as <- _; congruence].
  destruct (crepSem.crep_primop pop ws) as [rws|] eqn:Ep; [|injection H as <- _; congruence].
  destruct (LENGTH lhss =? LENGTH rws) eqn:El; [|injection H as <- _; congruence].
  destruct (EVERY _ lhss) eqn:Ee; [|injection H as <- _; congruence].
  destruct (ALL_DISTINCT lhss) eqn:Ed; [|injection H as <- _; congruence].
  cbn [andb] in H. injection H as <- <-.
  destruct Hr as (R1 & R2 & R3 & R4 & R5).
  destruct (rhss_rel rhss ws _ t ctxt l Er R5) as (nr & Enr & Hg).
  destruct (lhss_rel lhss _ _ ctxt l Ee Ed R5) as (nl & Enl & Len & Hdom & Hdist).
  apply N.eqb_eq in El.
  exists 0, NONE, (set_vars nl (MAP wlab_wloc rws) t). split; [apply unchanged; [assumption|intro; cbn [resume need];lia]|].
  rewrite set_clock_add0. split.
  { cbn [compile]. rewrite Enl, Enr. unfold_eval.
    rewrite Hg, (crep_primop_loop_primop _ _ _ Ep).
    replace (LENGTH nl =? LENGTH (MAP wlab_wloc rws)) with true; [reflexivity|].
    symmetry; apply N.eqb_eq. rewrite Len, El, !LENGTH_length, length_map. reflexivity. }
  split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
  split; [reflexivity|].
  apply locals_rel_upd_list; assumption.
Qed.

Lemma priced_nc_ExtCall s f ptr1 len1 ptr2 len2 : priced_nc_P (crepLang.ExtCall f ptr1 len1 ptr2 len2) s.
Proof.
  intros res s1 t ctxt l H Hne Hr. pose proof (crepSem.evaluate_clock _ _ _ _ H) as Fuel. crep_step H.
  destruct (FLOOKUP (crepSem.locals s) len1) as [[w]|] eqn:E1; [|injection H as <- _; congruence].
  destruct (FLOOKUP (crepSem.locals s) ptr1) as [[w2]|] eqn:E2; [|injection H as <- _; congruence].
  destruct (FLOOKUP (crepSem.locals s) len2) as [[w3]|] eqn:E3; [|injection H as <- _; congruence].
  destruct (FLOOKUP (crepSem.locals s) ptr2) as [[w4]|] eqn:E4; [|injection H as <- _; congruence].
  destruct (read_bytearray w2 (w2n w) _) as [bytes|] eqn:Eb1; [|injection H as <- _; congruence].
  destruct (read_bytearray w4 (w2n w3) _) as [bytes2|] eqn:Eb2; [|injection H as <- _; congruence].
  destruct Hr as (R1 & R2 & R3 & R4 & R5).
  destruct (proj2 (proj2 (proj2 R5)) _ _ E1) as (lc & Hlc & _ & Llc).
  destruct (proj2 (proj2 (proj2 R5)) _ _ E2) as (pc & Hpc & _ & Lpc).
  destruct (proj2 (proj2 (proj2 R5)) _ _ E3) as (lc' & Hlc' & _ & Llc').
  destruct (proj2 (proj2 (proj2 R5)) _ _ E4) as (pc' & Hpc' & _ & Lpc').
  cbn [wlab_wloc] in Llc, Lpc, Llc', Lpc'.
  assert (Hsub : domain l SUBSET domain (locals t)) by apply R5.
  assert (Hmem : forall x b, panSem.mem_load_byte (crepSem.memory s) (crepSem.memaddrs s)
                               (crepSem.be s) x = SOME b ->
                 mem_load_byte_aux (memory t) (mdomain t) (be t) x = SOME b).
  { intros x b Hx. rewrite <- (proj1 R1), <- (proj1 (proj2 (proj2 (proj2 R1)))).
    exact (mem_load_byte_rel _ _ _ _ _ _ R2 Hx). }
  pose proof (read_bytearray_rel _ _ Hmem _ _ _ Eb1) as Tb1.
  pose proof (read_bytearray_rel _ _ Hmem _ _ _ Eb2) as Tb2.
  assert (Hff : ffi t = crepSem.ffi s) by (symmetry; apply R1).
  cbn [compile]. rewrite Hpc, Hlc, Hpc', Hlc'.
  destruct (call_FFI (crepSem.ffi s) (ffi.ExtCall f) bytes bytes2) as [nf nb|o] eqn:Ef;
    injection H as <- <-.
  - exists 0, NONE,
      (set_ffi nf (set_memory (write_bytearray w4 nb (memory t) (mdomain t) (be t))
                     (set_locals (inter (locals t) l) t))). split; [apply unchanged; [assumption|intro; cbn [resume need];lia]|].
    rewrite set_clock_add0. split.
    { unfold_eval. rewrite Llc, Lpc, Llc', Lpc'. unfold cut_state.
      destruct (classical_dec _) as [_|Hn]; [|contradiction].
      cbv beta iota. cbn [set_locals memory mdomain be ffi]. rewrite Tb1, Tb2, Hff, Ef.
      reflexivity. }
    split; [srel R1|]. split.
    { cbn [crepSem.set_ffi crepSem.set_memory crepSem.memory crepSem.memaddrs crepSem.be
           set_ffi set_memory set_locals memory].
      rewrite (proj1 R1), (proj1 (proj2 (proj2 (proj2 R1)))).
      apply write_bytearray_mem_rel. rewrite <- (proj1 R1). exact R2. }
    split; [exact R3|]. split; [exact R4|]. split; [reflexivity|].
    destruct R5 as (Hd & Hm & Hs & Hl). split; [exact Hd|]. split; [exact Hm|]. split.
    + intros k Hk. unfold pred_set.IN in *. cbn [set_ffi set_memory set_locals locals].
      rewrite domain_inter. split; [exact (Hs k Hk)|exact Hk].
    + intros vn x Hx. destruct (Hl vn x Hx) as (k & Hk & Hkd & Hlk). exists k.
      split; [exact Hk|]. split; [exact Hkd|].
      cbn [set_ffi set_memory set_locals locals]. rewrite lookup_inter_alt.
      destruct (decide _); [exact Hlk|contradiction].
  - exists 0, (SOME (FinalFFI o)), (call_env [] (set_locals (inter (locals t) l) t)). split; [apply unchanged; [assumption|intro; cbn [resume need];lia]|].
    rewrite set_clock_add0. split.
    { unfold_eval. rewrite Llc, Lpc, Llc', Lpc'. unfold cut_state.
      destruct (classical_dec _) as [_|Hn]; [|contradiction].
      cbv beta iota. cbn [set_locals memory mdomain be ffi]. rewrite Tb1, Tb2, Hff, Ef.
      reflexivity. }
    split; [srel R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
    split; [reflexivity|exact Logic.I].
Qed.


End NCompile.
