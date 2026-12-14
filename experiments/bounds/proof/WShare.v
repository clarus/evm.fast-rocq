(** Finite clock refinement of Galette word_to_stackProof. See wordstack.py. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.num.extra_theories Require Import bit.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.rich_list Require Import lastn.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words byte.
From Galette.HOL.src.n_bit.words Require Import lemmas fcp_defs.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist sptree.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.misc.misc Require Import fromList2.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend.reg_alloc Require Import reg_alloc parmove.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.
From Galette.cakeml.compiler.backend Require Import backend_common stackLang.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend Require Import word_to_stack.
From Galette.cakeml.compiler.backend.semantics Require Import wordConvs.
From Galette.cakeml.compiler.backend.semantics Require wordSem.
From Galette.cakeml.compiler.backend.semantics.wordProps Require stack_swap stack_max clock dec_clock.
From Galette.cakeml.compiler.backend.semantics Require Import stackSem stackProps.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require Import basic compile_props state_rel gc stack_rel moves inst comp_lemmas syntax.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.

Section ShareInst.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t).

Theorem evaluate_ShareInst_Load : forall ac k f f' s t lens op v ad offset res s1,
  wordSem.evaluate (wordLang.ShareInst op (2 * v) (wordLang.Op asm.Add [wordLang.Var (2 * ad); wordLang.Const offset]), s) = (res, s1) /\
  res <> SOME wordSem.Error /\
  state_rel ac k f f' s t lens 0 /\
  v < f' + k /\
  ad < f' + k /\
  (op = asm.Load \/ op = Load8 \/ op = Load16 \/ op = Load32) ->
  exists ck, ck = 1 /\ exists t1,
    evaluate (wShareInst op (2 * v) (Addr (2 * ad) offset) (k, (f, f')), set_clock (ck + clock t) t) =
      (OPTION_MAP compile_result res, t1) /\
    ((exists fv, res = SOME (wordSem.FinalFFI fv) /\ wordSem.ffi s1 = ffi t1 /\ wordSem.clock s1 = clock t1) \/
     (res = NONE /\ state_rel ac k f f' s1 t1 lens 0)).
Proof.
  intros ac k f f' s t lens op v ad offset res s1 (Hev & Hres & H & Hv & Had & Hop).
  apply wshare_inv in Hev as (x & [(Hg & Hs) | ->]); [|congruence].
  exists 1. split;[reflexivity|].
  destruct Hop as [-> | [-> | [-> | ->]]]; cbn [wShareInst];
    destruct (wReg1 (2 * ad) (k, (f, f'))) as [l n2] eqn:Ew; destruct (load_ad ac k f f' s t lens ad x l n2 H Hg Ew) as (t1' & E1 & Hc & H1 & G);
    rewrite (load_clock _ _ _ _ _ E1); rewrite Hc;
    unfold wRegWrite1; rewrite mul2_div2;
    (destruct (v <? k) eqn:Ek; to_prop;
     [ rewrite ev_shmemop; rewrite (sword_exp_add_const _ n2 x offset) by (unfold stackSem.get_var; stk_fields; exact G);
       stk_fields; rewrite (proj2 (N.eqb_neq _ _)) by lia; rewrite dec_clock_set_clock', state_with_const;
       (match type of Hs with wordSem.share_inst ?op _ ?ad' _ = _ => destruct (share_load_lemma2 ac k f f' s t1' lens op v ad' res s1) as (t2 & E2 & HR); [split; [exact Hs|]; split; [exact H1|]; split; [lia|]; split; [auto|exact Hres]|] end);
       rewrite E2; eexists; split; [reflexivity|exact HR]
     | rewrite ev_seq, ev_shmemop; rewrite (sword_exp_add_const _ n2 x offset) by (unfold stackSem.get_var; stk_fields; exact G);
       stk_fields; rewrite (proj2 (N.eqb_neq _ _)) by lia; rewrite dec_clock_set_clock', state_with_const;
       (match type of Hs with wordSem.share_inst ?op _ ?ad' _ = _ => destruct (share_load_lemma1 ac k f f' s t1' lens op v ad' res s1) as (t2 & E2 & HR); [split; [exact Hs|]; split; [exact H1|]; split; [exact Hv|]; split; [lia|]; split; [auto|exact Hres]|] end);
       rewrite E2;
       destruct HR as [(fv & -> & HR1 & HR2)|(-> & HR & (xk & Hxk) & HS2 & HL2)];
       [ eexists; split; [reflexivity|left; eauto]
       | cbn [OPTION_MAP option_map]; rewrite ev_stackstore;
         assert (Hb : (stack_space t1' + f <= LENGTH (stackSem.stack t1') /\ use_stack t1' /\ (f' <> 0 -> f = f' + 1))%N)
           by (sr_destr H1; split; [lia|]; split; [exact Hus|]; intros Hf; destruct (f' =? 0) eqn:Ef; [apply N.eqb_eq in Ef; lia|lia]);
         destruct Hb as (Hb1 & Hb2 & Hb3);
         rewrite (sh_mem_op_use_stack _ _ _ _ _ _ E2);
         unfold is_true in Hb2; rewrite Hb2; cbn [negb];
         rewrite (proj2 (N.leb_gt _ _)) by lia; unfold stackSem.get_var; rewrite Hxk;
         eexists; split; [reflexivity|]; right; split; [reflexivity|];
         rewrite Hxk in HR; cbn [THE] in HR; replace (f - 1 - (v - k))%N with (f + k - (v + 1))%N by lia; exact HR ] ]).
Qed.

Lemma wReg1_neq k f f' r l n : wReg1 r (k, (f, f')) = (l, n) -> n <> k + 1.
Proof. unfold wReg1. cbv zeta. destruct (r DIV 2 <? k) eqn:E; to_prop; intros H; injection H as _ <-; lia. Qed.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "evaluate_ShareInst_Store" *)
Theorem evaluate_ShareInst_Store : forall ac k f f' s t lens op v ad offset res s1,
  wordSem.evaluate (wordLang.ShareInst op (2 * v) (wordLang.Op asm.Add [wordLang.Var (2 * ad); wordLang.Const offset]), s) = (res, s1) /\
  state_rel ac k f f' s t lens 0 /\
  v < f' + k /\
  ad < f' + k /\
  res <> SOME wordSem.Error /\
  (op = asm.Store \/ op = Store8 \/ op = Store16 \/ op = Store32) ->
  exists ck, ck = 1 /\ exists t1,
    evaluate (wShareInst op (2 * v) (Addr (2 * ad) offset) (k, (f, f')), set_clock (ck + clock t) t) =
      (OPTION_MAP compile_result res, t1) /\
    ((exists fv, res = SOME (wordSem.FinalFFI fv) /\ wordSem.ffi s1 = ffi t1 /\ wordSem.clock s1 = clock t1) \/
     (res = NONE /\ state_rel ac k f f' s1 t1 lens 0)).
Proof.
  intros ac k f f' s t lens op v ad offset res s1 (Hev & H & Hv & Had & Hres & Hop).
  apply wshare_inv in Hev as (x & [(Hg & Hs) | ->]); [|congruence].
  exists 1. split;[reflexivity|].
  destruct Hop as [-> | [-> | [-> | ->]]]; cbn [wShareInst];
    destruct (wReg1 (2 * ad) (k, (f, f'))) as [l n2] eqn:Ew;
    pose proof (wReg1_neq _ _ _ _ _ _ Ew) as Hn2;
    destruct (load_ad ac k f f' s t lens ad x l n2 H Hg Ew) as (t1' & E1 & Hc & H1 & G);
    unfold wReg2; rewrite mul2_div2;
    (destruct (v <? k) eqn:Ek; to_prop; cbv beta iota; rewrite wStackLoad_append;
     rewrite (load_clock _ _ _ _ _ E1); rewrite Hc;
     [ rewrite wStackLoad_nil, ev_shmemop; rewrite (sword_exp_add_const _ n2 x offset) by (unfold stackSem.get_var; stk_fields; exact G);
       stk_fields; rewrite (proj2 (N.eqb_neq _ _)) by lia; rewrite dec_clock_set_clock', state_with_const;
       (match type of Hs with wordSem.share_inst ?op _ ?ad' _ = _ =>
          destruct (share_store_lemma2 ac k f f' s t1' lens op v ad' res s1) as (t2 & E2 & HR);
          [split; [exact Hs|]; split; [exact H1|]; split; [lia|]; split; [auto|exact Hres]|] end);
       rewrite E2; eexists; split; [reflexivity|exact HR]
     | cbn [wStackLoad]; rewrite ev_seq, ev_stackload; stk_fields;
       assert (Hb : (stack_space t1' + f <= LENGTH (stackSem.stack t1') /\ use_stack t1' /\ (f' <> 0 -> f = f' + 1))%N)
         by (sr_destr H1; split; [lia|]; split; [exact Hus|]; intros Hf; destruct (f' =? 0) eqn:Ef; [apply N.eqb_eq in Ef; lia|lia]);
       destruct Hb as (Hb1 & Hb2 & Hb3); unfold is_true in Hb2; rewrite Hb2; cbn [negb];
       rewrite (proj2 (N.ltb_lt _ _)) by lia;
       rewrite ev_shmemop; rewrite (sword_exp_add_const _ n2 x offset)
         by (unfold stackSem.get_var, stackSem.set_var; stk_fields; rewrite FLOOKUP_UPDATE, decide_False by lia; exact G);
       unfold stackSem.set_var; stk_fields; rewrite (proj2 (N.eqb_neq _ _)) by lia;
       replace (dec_clock (set_regs (regs t1' |+ (k + 1, EL (stack_space t1' + (f - 1 - (v - k))) (stackSem.stack t1'))) (set_clock (1 + clock t1') t1')))
         with (set_regs (regs t1' |+ (k + 1, EL (stack_space t1' + (f + k - (v + 1))) (stackSem.stack t1'))) t1')
         by (replace (f - 1 - (v - k))%N with (f + k - (v + 1))%N by lia; unfold dec_clock; stk_fields;
             replace (1 + clock t1' - 1)%N with (clock t1') by lia; destruct t1'; reflexivity);
       (match type of Hs with wordSem.share_inst ?op _ ?ad' _ = _ =>
          destruct (share_store_lemma1 ac k f f' s t1' lens op v ad' res s1) as (t2 & E2 & HR);
          [split; [exact Hs|]; split; [exact H1|]; split; [lia|]; split; [auto|exact Hres]|] end);
       rewrite E2; eexists; split; [reflexivity|exact HR] ]).
Qed.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "evaluate_ShareInst_correct_lemma" *)
Theorem evaluate_ShareInst_correct_lemma : forall ac k f f' s t lens op v ad offset res s1,
  wordSem.evaluate (wordLang.ShareInst op (2 * v) (wordLang.Op asm.Add [wordLang.Var (2 * ad); wordLang.Const offset]), s) = (res, s1) /\
  res <> SOME wordSem.Error /\
  state_rel ac k f f' s t lens 0 /\
  v < f' + k /\
  ad < f' + k ->
  exists ck, ck = 1 /\ exists t1,
    evaluate (wShareInst op (2 * v) (Addr (2 * ad) offset) (k, (f, f')), set_clock (ck + clock t) t) =
      (OPTION_MAP compile_result res, t1) /\
    ((res = NONE /\ state_rel ac k f f' s1 t1 lens 0) \/
     (exists fv, res = SOME (wordSem.FinalFFI fv) /\ wordSem.ffi s1 = ffi t1 /\ wordSem.clock s1 = clock t1)).
Proof.
  intros ac k f f' s t lens op v ad offset res s1 (Hev & Hres & H & Hv & Had).
  destruct op.
  1-4: match type of Hev with context [wordLang.ShareInst ?op _ _] =>
    destruct (evaluate_ShareInst_Load ac k f f' s t lens op v ad offset res s1) as (ck & Paid & t1 & E & HR);
    [split; [exact Hev|]; split; [exact Hres|]; split; [exact H|]; split; [exact Hv|]; split; [exact Had|auto]
    |exists ck; split;[exact Paid|];exists t1; split; [exact E|tauto]] end.
  all: match type of Hev with context [wordLang.ShareInst ?op _ _] =>
    destruct (evaluate_ShareInst_Store ac k f f' s t lens op v ad offset res s1) as (ck & Paid & t1 & E & HR);
    [split; [exact Hev|]; split; [exact H|]; split; [exact Hv|]; split; [exact Had|]; split; [exact Hres|auto]
    |exists ck; split;[exact Paid|];exists t1; split; [exact E|tauto]] end.
Qed.

End ShareInst.
