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

From Galette.cakeml.compiler.backend.semantics.wordProps Require consts.
From Galette.cakeml.semantics.proofs Require Import semanticsProps.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.HOL.src.coalgebras Require Import llist.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.

From Candidate Require Import SlimPrice SlimSimple SlimBranch SlimIO SlimLoop SlimTail SlimReturn SlimFull.
Section Sem1.
Context {a : N} {c ffi_t : Type}.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "evaluate_Seq_Skip" *)
Theorem evaluate_Seq_Skip : forall (p : prog a) (s : stackSem.state a c ffi_t),
  evaluate (Seq Skip p, s) = evaluate (p, s).
Proof. intros p s. rewrite ev_seq, ev_skip. reflexivity. Qed.

(** Galette-only. *)
Lemma state_rel_ffi_clock ac k f f' (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t) lens extra :
  state_rel ac k f f' s t lens extra -> wordSem.ffi s = ffi t /\ wordSem.clock s = clock t.
Proof. intros H. sr_destr H. split; [symmetry; exact Hffi|exact Hclock]. Qed.

Lemma n2w_neq0 n : good_dimindex a -> 0 < n -> n < 4 -> (n2w n : word a) <> n2w 0.
Proof.
  intros Hg H1 H2 E. apply n2w_11 in E.
  assert (H : 4 < dimword a) by (unfold dimword; destruct Hg as [Hg|Hg]; rewrite Hg; reflexivity).
  rewrite !N.mod_small in E by lia. lia.
Qed.

(** HOL's [comp_Call_lemma] (an ML binding) is inlined in [comp_Call]. *)
(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_Call" *)
Theorem comp_Call : forall ac start (s : wordSem.state a (N * c) ffi_t) k res s1 (t : stackSem.state a c ffi_t) lens,
  wordSem.evaluate (wordLang.Call NONE (SOME start) [0] NONE, s) = (res, s1) /\
  res <> SOME wordSem.Error /\ state_rel ac k 0 0 s t lens 0 ->
  exists ck, paid (wordLang.Call NONE (SOME start) [0] NONE) s s1 res ck /\ exists (t1 : stackSem.state a c ffi_t) res1,
    evaluate (Call NONE (inl start) NONE, set_clock (clock t + ck) t) = (res1, t1) /\
    (n2w 1 : word a) <> n2w 0 /\ (n2w 2 : word a) <> n2w 0 /\
    if ⌜OPTION_MAP compile_result res = res1⌝ then
      wordSem.ffi s1 = ffi t1 /\ wordSem.clock s1 = clock t1
    else
      res1 = SOME (Halt (Word (n2w 2))) /\
      isPREFIX (io_events (ffi t1)) (io_events (wordSem.ffi s1)) /\
      the (wordSem.stack_limit s1 + 1) (wordSem.stack_max s1) > wordSem.stack_limit s1.
Proof.
  intros ac start s k res s1 t lens (Hev & Hres & H).
  pose proof H as HS. sr_destr HS.
  destruct (comp_correct ac (wordLang.Call NONE (SOME start) [0] NONE) s k 0 0 res s1 t Nil (LENGTH (bitmaps t)) Nil
              (LENGTH (bitmaps t)) (Seq Skip (Call NONE (inl start) NONE)) lens) as (ck & Bound & t1 & res1 & Ev & HR).
  { split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|].
    split; [cbn; reflexivity|]. split; [cbn; lia|]. split; [cbn; lia|]. split; [cbn; reflexivity|].
    split; [intros z Hz; cbn in Hz; cbv [pred_set.IN pred_set.UNION pred_set.EMPTY] in Hz; tauto|]. cbn [wordLang.max_var MAX_LIST]. rewrite ?MAX_max. lia. }
  exists ck. split;[exact Bound|]. exists t1, res1. rewrite evaluate_Seq_Skip in Ev. split; [exact Ev|].
  split; [apply n2w_neq0; [exact Hgd|lia|lia]|]. split; [apply n2w_neq0; [exact Hgd|lia|lia]|].
  destruct (decide (OPTION_MAP compile_result res = res1)) as [E|E].
  - rewrite bd_true' by exact E. rewrite bd_false' in HR by (intros C; exact (C E)).
    destruct res as [[x ys|x y|bn|cn| | |fe|]|];
      first [ exact HR
            | exact (state_rel_ffi_clock _ _ _ _ _ _ _ _ HR)
            | exact (state_rel_ffi_clock _ _ _ _ _ _ _ _ (proj1 HR))
            | destruct HR as (l0 & l & HR0 & _); exact (state_rel_ffi_clock _ _ _ _ _ _ _ _ HR0) ].
  - rewrite bd_false' by exact E. rewrite bd_true' in HR by exact E. exact HR.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "state_rel_with_clock" *)
Theorem state_rel_with_clock : forall ac a0 (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t) lens extra k,
  state_rel ac a0 0 0 s t lens extra ->
  state_rel ac a0 0 0 (wordSem.set_clock k s) (set_clock k t) lens extra.
Proof.
  intros ac a0 s t lens extra k H. sr_destr H. sr_split; ws_fields; stk_fields; try assumption; reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "word_Call_NONE_not_Break_Continue" *)
Theorem word_Call_NONE_not_Break_Continue : forall dest args handler (s : wordSem.state a c ffi_t) res s',
  wordSem.evaluate (wordLang.Call NONE dest args handler, s) = (res, s') ->
  (forall n, res <> SOME (wordSem.Break n)) /\ (forall n, res <> SOME (wordSem.Continue n)).
Proof.
  intros dest args handler s res s' Hev. rewrite wordSem.evaluate_eqn in Hev. cbn [wordSem.evaluate_body] in Hev.
  destruct (wordSem.get_vars args s); [|injection Hev as <- _; split; intros n0; discriminate].
  destruct (wordSem.bad_dest_args dest args); [injection Hev as <- _; split; intros n0; discriminate|].
  destruct (wordSem.find_code _ _ _ _) as [[args1 [prog ss]]|]; [|injection Hev as <- _; split; intros n0; discriminate].
  destruct (⌜handler = NONE⌝); [|injection Hev as <- _; split; intros n0; discriminate].
  destruct (wordSem.clock s =? 0); [injection Hev as <- _; split; intros n0; discriminate|].
  match type of Hev with context [wordSem.evaluate ?X] => destruct (wordSem.evaluate X) as [r s2] end. destruct (wordSem.bad_fun_return r) eqn:Eb.
  - injection Hev as <- _; split; intros n0; discriminate.
  - injection Hev as <- _. split; intros n0 ->; discriminate Eb.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "stack_Call_NONE_not_Break_Continue" *)
Theorem stack_Call_NONE_not_Break_Continue : forall dest handler (s : stackSem.state a c ffi_t) res s',
  evaluate (Call NONE dest handler, s) = (res, s') ->
  (forall n, res <> SOME (Break n)) /\ (forall n, res <> SOME (Continue n)).
Proof.
  intros dest handler s res s' Hev. rewrite evaluate_eqn in Hev. cbn [evaluate_body] in Hev.
  destruct (find_code _ _ _); [|injection Hev as <- _; split; intros n0; discriminate].
  destruct (negb _); [injection Hev as <- _; split; intros n0; discriminate|].
  destruct (clock s =? 0); [injection Hev as <- _; split; intros n0; discriminate|].
  destruct (fix_clock _ _) as [r s2]. destruct (bad_fun_return r) eqn:Eb.
  - injection Hev as <- _; split; intros n0; discriminate.
  - injection Hev as <- _. split; intros n0 ->; discriminate Eb.
Qed.

End Sem1.
Section Init.
Context {a : N} {c ffi_t : Type}.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "init_state_ok_def" *)
Definition init_state_ok (ac : asm_config a) (k : N) (t : stackSem.state a c ffi_t)
    (coracle : N -> (N * c) * list (N * (N * wordLang.prog a))) : Prop :=
  4 < k /\ good_dimindex a /\ 8 <= dimindex a /\
  use_stack t /\ use_store t /\ use_alloc t /\ stack_max.gc_fun_ok (gc_fun t) /\
  stack_space t <= LENGTH (stackSem.stack t) /\
  FLOOKUP (regs t) 0 = SOME (Loc 1 0) /\
  LENGTH (bitmaps t) + 1 < dimword a /\
  isPREFIX [n2w 4] (bitmaps t) /\
  LENGTH (stackSem.stack t) < dimword a /\
  DROP (stack_space t) (stackSem.stack t) = [Word (n2w 0)] /\
  Handler IN FDOM (store t) /\
  LENGTH (bitmaps t) + LENGTH (wordSem.buffer_buffer (data_buffer t)) +
    wordSem.space_left (data_buffer t) + 1 < dimword a /\
  compile_oracle t = (fun n =>
    let '((bm0, cfg), progs) := coracle n in
    let '(progs, (fs, bm)) := compile_word_to_stack ac false k progs (Nil, bm0) in
    (cfg, (progs, append (FST bm)))) /\
  (forall n, let '((bm0, cfg), progs) := coracle n in
    EVERY (fun p => post_alloc_conventions k (SND (SND p))) progs /\
    EVERY (fun p => flat_exp_conventions (SND (SND p))) progs /\
    EVERY (fun p => negb (wordLang.raise_stub_location =? FST p)) progs /\
    EVERY (fun p => negb (wordLang.store_consts_stub_location =? FST p)) progs /\
    (n = 0 -> bm0 = LENGTH (bitmaps t))).

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "make_init_def" *)
Definition make_init (ac : asm_config a) (k : N) (t : stackSem.state a c ffi_t)
    (code : num_map (N * wordLang.prog a)) (coracle : N -> (N * c) * list (N * (N * wordLang.prog a)))
    : wordSem.state a (N * c) ffi_t :=
  {| wordSem.locals := insert 0 (Loc 1 0) LN;
     wordSem.locals_size := SOME 0;
     wordSem.fp_regs := fp_regs t;
     wordSem.store := store t \\ Handler;
     wordSem.stack := [];
     wordSem.stack_limit := LENGTH (stackSem.stack t);
     wordSem.stack_max := @wordSem.stack_size a [];
     wordSem.state_stack_size :=
       mapi (fun n '(arg_count, prog) => FST (SND (compile_prog ac false prog arg_count k (Nil, 0)))) code;
     wordSem.memory := memory t;
     wordSem.mdomain := mdomain t;
     wordSem.sh_mdomain := sh_mdomain t;
     wordSem.permute := K I;
     wordSem.compile := (fun '(bm0, cfg) progs =>
       let '(progs, (fs, bm)) := compile_word_to_stack ac false k progs (Nil, bm0) in
       OPTION_MAP (fun '(bytes, cfg) => (bytes, (append (FST bm), (SND bm, cfg)))) (stackSem.compile t cfg progs));
     wordSem.compile_oracle := coracle;
     wordSem.code_buffer := code_buffer t;
     wordSem.data_buffer := data_buffer t;
     wordSem.gc_fun := gc_fun t;
     wordSem.handler := 0;
     wordSem.clock := clock t;
     wordSem.termdep := 0;
     wordSem.code := code;
     wordSem.be := be t;
     wordSem.ffi := ffi t |}.

Lemma compile_prog_f ac perf (p : wordLang.prog a) n k bm bm' :
  FST (SND (compile_prog ac perf p n k bm)) = FST (SND (compile_prog ac perf p n k bm')).
Proof.
  unfold compile_prog. cbv zeta.
  destruct (comp _ _ _ bm _) as [q1 b1]. destruct (comp _ _ _ bm' _) as [q2 b2]. reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "init_state_ok_IMP_state_rel" *)
Theorem init_state_ok_IMP_state_rel : forall ac k (t : stackSem.state a c ffi_t) code coracle,
  lookup wordLang.raise_stub_location (stackSem.code t) = SOME (raise_stub false k) /\
  lookup wordLang.store_consts_stub_location (stackSem.code t) = SOME (store_consts_stub k) /\
  (forall n word_prog arg_count,
     lookup n code = SOME (arg_count, word_prog) ->
     post_alloc_conventions k word_prog /\
     flat_exp_conventions word_prog /\
     exists bs i bs2 i2 f stack_prog,
       compile_prog ac false word_prog arg_count k (bs, i) = (stack_prog, (f, (bs2, i2))) /\
       LENGTH (append bs) <= i /\ i - LENGTH (append bs) <= LENGTH (bitmaps t) /\
       isPREFIX (append bs2) (DROP (i - LENGTH (append bs)) (bitmaps t)) /\
       lookup n (stackSem.code t) = SOME stack_prog) /\
  domain (stackSem.code t) =
    wordLang.raise_stub_location INSERT wordLang.store_consts_stub_location INSERT domain code /\
  init_state_ok ac k t coracle ->
  state_rel ac k 0 0 (make_init ac k t code coracle) t [] 0.
Proof.
  intros ac k t code coracle (Hr & Hs & Hc & Hd & Hi).
  unfold init_state_ok in Hi.
  destruct Hi as (Hk & Hgd & H8 & Hus & Hust & Hua & Hgc & Hsp & Hr0 & Hlb & Hpre & Hls & Hdrop & HH & Hlen & Hco & Hcon).
  assert (Hbm : exists bl, bitmaps t = n2w 4 :: bl).
  { destruct (bitmaps t) as [|b bl]; cbn in Hpre; [discriminate|]. unfold is_true in Hpre.
    apply andb_prop in Hpre as [Hb _]. apply bool_decide_spec in Hb. subst b. eauto. }
  destruct Hbm as [bl Ebl].
  assert (HLd : LENGTH (stackSem.stack t) - stack_space t = 1).
  { pose proof (f_equal LENGTH Hdrop) as E. rewrite LENGTH_DROP' in E. exact E. }
  unfold make_init. sr_split; ws_fields; try assumption; try reflexivity.
  - intros n wp ac' Hl. destruct (Hc n wp ac' Hl) as (P1 & P2 & bs & i & bs2 & i2 & f & sp & Ecp & B1 & B2 & B3 & B4).
    split; [exact P1|]. split; [exact P2|]. exists bs, i, bs2, i2, f, sp.
    split; [exact Ecp|]. split; [exact B1|]. split; [exact B2|]. split; [exact B3|]. split; [exact B4|].
    rewrite lookup_mapi, Hl. cbn [option_map the].
    rewrite (compile_prog_f ac false wp ac' k (Nil, 0) (bs, i)), Ecp. reflexivity.
  - rewrite Ebl, LENGTH_cons'. lia.
  - rewrite Ebl. reflexivity.
  - lia.
  - unfold stack_size_rel. split; [intros C; lia|]. split; [reflexivity|].
    intros sm Hsm. cbn in Hsm. injection Hsm as <-. split; [lia|]. split; [reflexivity|].
    exists 1. split; [reflexivity|lia].
  - unfold stack_rel. split; [reflexivity|]. exists []. rewrite N.add_0_r, DROP_DROP_EQ, N.add_0_l, Hdrop.
    split; [cbn; try rewrite decide_True by reflexivity; reflexivity|]. split; [|exact Logic.I].
    intros [C _]. cbn in C. lia.
  - intros n v Hn. rewrite lookup_insert in Hn. destruct (decide (n = 0)) as [->|Hn0]; [|discriminate].
    injection Hn as <-. split; [reflexivity|]. replace (0 DIV 2) with 0 by reflexivity.
    rewrite (proj2 (N.ltb_lt 0 k)) by lia. exact Hr0.
Qed.

End Init.

Section CompileSem.
Context {a : N} {c ffi_t : Type}.

(** HOL's [init_state_ok_semantics] and [init_state_ok_semantics'] (ML
    bindings) are inlined in [compile_semantics]. *)
(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "compile_semantics" *)
Theorem setup_compiler : forall (asm_conf : asm_config a) (code : list (N * (N * wordLang.prog a)))
    (t : stackSem.state a c ffi_t) k coracle,
  stackSem.code t = fromAList (SND (SND (SND (word_to_stack.compile asm_conf false code)))) /\
  k = reg_count asm_conf - (5 + LENGTH (avoid_regs asm_conf)) /\
  init_state_ok asm_conf k t coracle /\
  ALOOKUP code wordLang.raise_stub_location = NONE /\
  ALOOKUP code wordLang.store_consts_stub_location = NONE /\
  isPREFIX (FST (word_to_stack.compile asm_conf false code)) (bitmaps t) /\
  EVERY (fun '(n, (m, prog)) => flat_exp_conventions prog &&
     post_alloc_conventions (reg_count asm_conf - (5 + LENGTH (avoid_regs asm_conf))) prog) code ->
  state_rel asm_conf k 0 0 (make_init asm_conf k t (fromAList code) coracle) t [] 0.
Proof.
  intros asm_conf code t k coracle (Hcode & Ek & Hi & Hr & Hs & Hpre & Hev).
  unfold word_to_stack.compile in Hcode, Hpre. cbv zeta in Hcode, Hpre. rewrite <- Ek in Hcode, Hpre, Hev.
  destruct (compile_word_to_stack asm_conf false k code (List [n2w 4], 1)) as [progs [fs [bms i']]] eqn:Ecw.
  cbn [FST SND fst snd] in Hcode, Hpre.
  assert (HR : state_rel asm_conf k 0 0 (make_init asm_conf k t (fromAList code) coracle) t [] 0).
  { apply init_state_ok_IMP_state_rel. split; [|split; [|split; [|split]]].
    - rewrite Hcode, lookup_fromAList. cbn [ALOOKUP]. rewrite decide_True by reflexivity. reflexivity.
    - rewrite Hcode, lookup_fromAList. cbn [ALOOKUP].
      rewrite decide_False by (cbv; discriminate). rewrite decide_True by reflexivity. reflexivity.
    - intros n wp ac' Hl. rewrite lookup_fromAList in Hl.
      pose proof (ALOOKUP_In _ _ _ Hl) as Hin. pose proof (EVERY_In _ _ _ Hev Hin) as Hc. cbn in Hc.
      apply andb_prop in Hc as [Hf Hp].
      split; [exact Hp|]. split; [exact Hf|].
      destruct (compile_word_to_stack_IMP_ALOOKUP asm_conf false code k (List [n2w 4]) 1 progs fs bms i' n ac' wp (bitmaps t))
        as (bs & i & bs2 & i2 & f & sp & Ecp & B1 & B2 & B3 & B4).
      { split; [exact Ecw|]. split; [exact Hl|]. cbn. split; [lia|]. split; [lia|].
        replace (1 - 1) with 0 by reflexivity. rewrite DROP_0_eq. exact Hpre. }
      exists bs, i, bs2, i2, f, sp. split; [exact Ecp|]. split; [exact B1|]. split; [exact B2|]. split; [exact B3|].
      rewrite Hcode, lookup_fromAList. cbn [ALOOKUP].
      assert (Hn1 : n <> wordLang.raise_stub_location) by (intros ->; congruence).
      assert (Hn2 : n <> wordLang.store_consts_stub_location) by (intros ->; congruence).
      rewrite !decide_False by congruence. exact B4.
    - rewrite Hcode, !domain_fromAList. cbn [MAP List.map fst].
      rewrite (MAP_FST_compile_word_to_stack _ _ _ _ _ _ _ Ecw).
      apply set_ext. intros x. unfold pred_set.INSERT, pred_set.IN. unfold is_true. rewrite !MEM_In. cbn [In].
      split; intros H; (destruct H as [H|[H|H]]; [left; congruence|right; left; congruence|right; right; exact H]).
    - exact Hi. }
  exact HR.
Qed.
End CompileSem.
