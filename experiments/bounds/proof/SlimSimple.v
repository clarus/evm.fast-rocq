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

From Candidate Require Import SlimPrice.
Section SimpleCases.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t).

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "Skip" *)
Lemma comp_correct_Skip ac s : comp_goal ac (wordLang.Skip, s).
Proof.
  goal_intro. wev Hev. injection Hev as <- <-. cbn [comp] in Hcomp. injection Hcomp as <- <- <-.
  exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. exists t, NONE. rewrite set_clock_add0, ev_skip. split; [reflexivity|].
  cbn [option_map]. rewrite bd_neq_false. exact H.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "Assign" *)
Lemma comp_correct_Assign ac v exp s : comp_goal ac (wordLang.Assign v exp, s).
Proof. goal_intro. cbn in Hflat. discriminate. Qed.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "Store" *)
Lemma comp_correct_Store ac exp v s : comp_goal ac (wordLang.Store exp v, s).
Proof. goal_intro. cbn in Hflat. discriminate. Qed.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "Break" *)
Lemma comp_correct_Break ac m s : comp_goal ac (wordLang.Break m, s).
Proof.
  goal_intro. wev Hev. injection Hev as <- <-. cbn [comp] in Hcomp. injection Hcomp as <- <- <-.
  exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. exists t, (SOME (Break m)). rewrite set_clock_add0, ev_break. split; [reflexivity|].
  cbn [option_map compile_result]. rewrite bd_neq_false. exact H.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "Continue" *)
Lemma comp_correct_Continue ac m s : comp_goal ac (wordLang.Continue m, s).
Proof.
  goal_intro. wev Hev. injection Hev as <- <-. cbn [comp] in Hcomp. injection Hcomp as <- <- <-.
  exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. exists t, (SOME (Continue m)). rewrite set_clock_add0, ev_continue. split; [reflexivity|].
  cbn [option_map compile_result]. rewrite bd_neq_false. exact H.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "Tick" *)
Lemma comp_correct_Tick ac s : comp_goal ac (wordLang.Tick, s).
Proof.
  goal_intro. wev Hev. cbn [comp] in Hcomp. injection Hcomp as <- <- <-.
  pose proof H as HS0. sr_destr HS0.
  exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. rewrite set_clock_add0, ev_tick, <- Hclock.
  destruct (wordSem.clock s =? 0) eqn:Ec; injection Hev as <- <-.
  - eexists; eexists; split; [reflexivity|]. cbn [option_map compile_result]. rewrite bd_neq_false.
    unfold wordSem.flush_state, empty_env. ws_fields. stk_fields. split; [symmetry; exact Hffi2|exact Hclock].
  - eexists; eexists; split; [reflexivity|]. cbn [option_map]. rewrite bd_neq_false.
    apply state_rel_dec_clock, H.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "MustTerminate" *)
Lemma comp_correct_MustTerminate ac p s : comp_goal ac (wordLang.MustTerminate p, s).
Proof.
  goal_intro. wev Hev. pose proof H as HS0. sr_destr HS0. rewrite Htd in Hev. cbn in Hev.
  injection Hev as <- _. congruence.
Qed.

End SimpleCases.

Lemma ev_opcurrheap {a c ffi_t} b v src (X : stackSem.state a c ffi_t) :
  evaluate (OpCurrHeap b v src, X) =
  if negb (use_store X) then (SOME Error, X) else
  match stackSem.word_exp X (wordLang.Op b [wordLang.Var src; wordLang.Lookup CurrHeap]) with
  | SOME w => (NONE, stackSem.set_var v (Word w) X)
  | _ => (SOME Error, X)
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Ltac pac H :=
  unfold post_alloc_conventions in H;
  cbn [wordLang.every_var wordLang.every_stack_var call_arg_convention wordLang.every_var_exp
       wordLang.every_var_imm wordLang.every_name] in H;
  winst_prep.

Ltac mxv H := cbn [wordLang.max_var wordLang.max_var_exp] in H; winst_prep.

Section SimpleCases2.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t).

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "Inst" *)
Lemma comp_correct_Inst ac i s : comp_goal ac (wordLang.Inst i, s).
Proof.
  goal_intro. wev Hev. cbn [comp] in Hcomp. injection Hcomp as <- <- <-.
  destruct (wordSem.inst i s) as [s'|] eqn:Ei; injection Hev as <- <-; [|congruence].
  unfold post_alloc_conventions in Hpac. cbn [wordLang.every_var wordLang.every_stack_var call_arg_convention] in Hpac.
  apply andb_prop in Hpac as [Hpac Hconv]. apply andb_prop in Hpac as [Hev' _]. cbn [wordLang.max_var] in Hmax.
  destruct (evaluate_wInst ac k f f' lens i s t s') as (t' & E & H' & _); [exact (conj Ei (conj Hev' (conj Hmax (conj Hconv H))))|].
  exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. exists t', NONE. rewrite set_clock_add0. split; [exact E|]. cbn [option_map]. rewrite bd_neq_false. exact H'.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "Get" *)
Lemma comp_correct_Get ac v name s : comp_goal ac (wordLang.Get v name, s).
Proof.
  goal_intro. wev Hev. cbn [comp] in Hcomp. injection Hcomp as <- <- <-.
  unfold wordSem.get_store in Hev. destruct (FLOOKUP (wordSem.store s) name) as [x|] eqn:Ex; injection Hev as <- <-; [|congruence].
  pac Hpac. mxv Hmax. pose proof (even_div2 v ltac:(assumption)) as Ev.
  pose proof H as HS0. sr_destr HS0.
  assert (Hx : FLOOKUP (store t) name = SOME x).
  { rewrite Hstore, DOMSUB_FLOOKUP_THM in Ex. destruct (decide (Handler = name)); [discriminate|exact Ex]. }
  rewrite Ev. destruct (wRegWrite1_thm1 ac k f f' s t lens (v / 2) (fun r => Get r name) x) as (t' & E & H' & _).
  { split; [exact H|]. split; [lia|]. intros n0 _. rewrite ev_get. unfold is_true in Hust. rewrite Hust, Hx. reflexivity. }
  exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. exists t', NONE. rewrite set_clock_add0. split; [exact E|]. cbn [option_map]. rewrite bd_neq_false. exact H'.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "Set" *)
Lemma comp_correct_Set ac name exp s : comp_goal ac (wordLang.Set_ name exp, s).
Proof.
  goal_intro. wev Hev.
  destruct exp as [w|r|nm|e|bop l|sh e1 e2]; cbn [flat_exp_conventions] in Hflat; try discriminate Hflat.
  cbn [wordSem.word_exp] in Hev.
  destruct (bool_decide (name = Handler) || bool_decide (name = BitmapBase)) eqn:Eh; [injection Hev as <- _; congruence|].
  apply orb_false_iff in Eh as [Eh1 Eh2]. apply bdf in Eh1. apply bdf in Eh2.
  destruct (wordSem.get_var r s) as [w|] eqn:Eg; injection Hev as <- <-; [|congruence].
  cbn [comp] in Hcomp. rewrite decide_False in Hcomp by exact Eh2.
  destruct (wReg1 r (k, (f, f'))) as [x1 r'] eqn:Ew. injection Hcomp as <- <- <-.
  pac Hpac.
  destruct (evaluate_wStackLoad_wReg1 ac k f f' r x1 r' s t lens w) as (t1 & E1 & Hc & HT1 & _ & _ & _ & _ & _ & G1);
    [split; [exact Ew|]; split; [assumption|]; split; [exact Eg|exact H]|].
  exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. rewrite set_clock_add0, evaluate_wStackLoad_seq, ev_seq, E1, ev_set.
  pose proof HT1 as HS0. sr_destr HS0. unfold is_true in Hust. rewrite Hust. cbn [negb]. rewrite G1.
  eexists; eexists; split; [reflexivity|]. cbn [option_map]. rewrite bd_neq_false.
  apply state_rel_set_store. split; [exact HT1|exact Eh1].
Qed.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "OpCurrHeap" *)
Lemma comp_correct_OpCurrHeap ac b dst src s : comp_goal ac (wordLang.OpCurrHeap b dst src, s).
Proof.
  goal_intro. wev Hev. cbn [wordSem.word_exp List.map wordSem.the_words] in Hev.
  destruct (wordSem.get_var src s) as [[x|]|] eqn:Eg; cbn [wordSem.the_words] in Hev; try (injection Hev as <- _; congruence).
  unfold wordSem.get_store in Hev.
  destruct (FLOOKUP (wordSem.store s) CurrHeap) as [[y|]|] eqn:Ey; cbn in Hev; try (injection Hev as <- _; congruence).
  destruct (wordLang.word_op b [x; y]) as [z|] eqn:Eop; cbn in Hev; injection Hev as <- <-; [|congruence].
  cbn [comp] in Hcomp. destruct (wReg1 src (k, (f, f'))) as [xs src_r] eqn:Ew. injection Hcomp as <- <- <-.
  pac Hpac. mxv Hmax.
  destruct (evaluate_wStackLoad_wReg1 ac k f f' src xs src_r s t lens (Word x)) as (t1 & E1 & Hc & HT1 & _ & _ & _ & _ & _ & G1);
    [split; [exact Ew|]; split; [assumption|]; split; [exact Eg|exact H]|].
  pose proof HT1 as HS0. sr_destr HS0.
  assert (Hy : FLOOKUP (store t1) CurrHeap = SOME (Word y)).
  { rewrite Hstore, DOMSUB_FLOOKUP_THM in Ey. destruct (decide (Handler = CurrHeap)); [discriminate|exact Ey]. }
  pose proof (even_div2 dst ltac:(assumption)) as Ed.
  exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. rewrite set_clock_add0, evaluate_wStackLoad_seq, ev_seq, E1. rewrite Ed.
  destruct (wRegWrite1_thm1 ac k f f' s t1 lens (dst / 2) (fun dst_r => OpCurrHeap b dst_r src_r) (Word z)) as (t' & E & H' & _).
  { split; [exact HT1|]. split; [lia|]. intros n0 _. rewrite ev_opcurrheap. unfold is_true in Hust. rewrite Hust. cbn [negb].
    unfold stackSem.get_var in G1. cbn [stackSem.word_exp List.map]. rewrite G1, Hy. cbn. rewrite Eop. reflexivity. }
  unfold wRegWrite1 in E. cbv beta iota zeta in E.
  rewrite E. eexists; eexists; split; [reflexivity|]. cbn [option_map]. rewrite bd_neq_false. exact H'.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "LocValue" *)
Lemma comp_correct_LocValue ac r l1 s : comp_goal ac (wordLang.LocValue r l1, s).
Proof.
  goal_intro. wev Hev. destruct (classical_dec _) as [Hl|Hl]; injection Hev as <- <-; [|congruence].
  cbn [comp] in Hcomp. injection Hcomp as <- <- <-.
  pac Hpac. mxv Hmax. pose proof (even_div2 r ltac:(assumption)) as Er.
  assert (Hlc : loc_check (code t) (l1, 0)) by (left; split; [reflexivity|]; apply (state_rel_code_domain _ _ _ _ _ _ _ _ H), Hl).
  rewrite Er. destruct (wRegWrite1_thm1 ac k f f' s t lens (r / 2) (fun r => LocValue r l1 0) (Loc l1 0)) as (t' & E & H' & _).
  { split; [exact H|]. split; [lia|]. intros n0 _. rewrite ev_locvalue. destruct (classical_dec _); [reflexivity|contradiction]. }
  exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. exists t', NONE. rewrite set_clock_add0. split; [exact E|]. cbn [option_map]. rewrite bd_neq_false. exact H'.
Qed.

End SimpleCases2.

Lemma ev_alloc {a c ffi_t} r (X : stackSem.state a c ffi_t) :
  evaluate (stackLang.Alloc r, X) =
  if negb (use_alloc X) then (SOME Error, X) else
  match stackSem.get_var r X with SOME (Word w) => stackSem.alloc w X | _ => (SOME Error, X) end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma MAX_LIST_In' (l : list N) m : In m l -> m <= MAX_LIST l.
Proof.
  induction l as [|x l IH]; intros H; [contradiction|]. cbn [MAX_LIST]. unfold MAX.
  destruct H as [->|H]; [destruct (N.ltb_spec m (MAX_LIST l)); lia|].
  specialize (IH H). destruct (N.ltb_spec x (MAX_LIST l)); lia.
Qed.

Lemma domain_toAList {A} `{EqDecision A} (t : num_map A) x : x IN domain t -> In x (MAP FST (toAList t)).
Proof.
  intros Hx. apply domain_lookup in Hx as [v Hv]. apply MEM_toAList in Hv. unfold is_true in Hv.
  rewrite MEM_In in Hv. apply (in_map FST _ _ Hv).
Qed.

Lemma every_name_dom (P : N -> bool) (names : wordLang.cutsets) x :
  is_true (wordLang.every_name P names) -> x IN domain (FST names) \/ x IN domain (SND names) -> is_true (P x).
Proof.
  unfold wordLang.every_name. intros H Hx. apply andb_prop in H as [H1 H2].
  destruct Hx as [Hx|Hx]; apply domain_toAList in Hx; [apply (EVERY_In _ _ _ H1 Hx)|apply (EVERY_In _ _ _ H2 Hx)].
Qed.

Section AllocCase.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t).

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "Alloc" *)
Lemma comp_correct_Alloc ac r names s : comp_goal ac (wordLang.Alloc r names, s).
Proof.
  goal_intro. wev Hev.
  destruct (wordSem.get_var r s) as [[w|]|] eqn:Eg; try (injection Hev as <- _; congruence).
  unfold post_alloc_conventions in Hpac.
  cbn [wordLang.every_var wordLang.every_stack_var call_arg_convention] in Hpac.
  apply andb_prop in Hpac as [Hpac Hr2]. apply andb_prop in Hpac as [Hpac Hst]. apply andb_prop in Hpac as [Hphy Hnm].
  apply N.eqb_eq in Hr2. subst r.
  assert (Hdom : forall x, x IN domain (FST names) \/ x IN domain (SND names) -> EVEN x /\ k <= x DIV 2).
  { intros x Hx. split.
    - apply is_phy_var_EVEN. exact (every_name_dom _ _ _ Hnm Hx).
    - pose proof (every_name_dom _ _ _ Hst Hx) as Hk. apply N.leb_le in Hk.
      apply N.div_le_lower_bound; lia. }
  pose proof H as HS0. sr_destr HS0.
  assert (Hg1 : FLOOKUP (regs t) 1 = SOME (Word w)) by (apply (state_rel_get_var_imp ac k f f' s t lens 0 1); split; [exact H|]; split; [exact Eg|lia]).
  cbn [comp] in Hcomp. destruct (wLive names (bs, n) (k, (f, f'))) as [q1 [bs1 n1]] eqn:Ew.
  injection Hcomp as <- <- <-.
  exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. rewrite set_clock_add0, ev_seq.
  destruct (wordSem.cut_envs names (wordSem.locals s)) as [envs|] eqn:Ecut.
  2:{ unfold wordSem.alloc in Hev. rewrite Ecut in Hev. injection Hev as <- _. congruence. }
  destruct (N.le_gt_cases 1 f) as [Hf|Hf].
  - destruct (evaluate_wLive ac k f f' lens names bs n q1 bs1 n1 s t envs) as (t5 & E5 & HR0 & HR & HL5 & HS5 & HG5).
    { split; [exact Ew|]. split; [intros x Hx; apply Hdom; left; exact Hx|].
      split; [intros x Hx; apply Hdom; right; exact Hx|]. split; [exact H|]. split; [exact Hf|]. split; [exact Ecut|].
      split; [exact Hbs1|]. split; [exact Hbs2|]. exact Hpre. }
    destruct (alloc_IMP_alloc ac k f f' lens w names s s1 t5 envs res) as (t1 & res1 & Ea & Hif).
    { split; [exact Hev|]. split; [intros x Hx; apply Hdom; left; exact Hx|].
      split; [intros x Hx; apply Hdom; right; exact Hx|]. split; [exact Hf|]. split; [exact HR|]. split; [exact HR0|].
      split; [exact Ecut|exact Hres]. }
    rewrite E5, ev_alloc. pose proof HR as HS1. sr_destr HS1. unfold is_true in Hua0. rewrite Hua0. cbn [negb].
    rewrite (HG5 1) by lia. unfold stackSem.get_var. rewrite Hg1, Ea.
    exists t1, res1. split; [reflexivity|].
    destruct (decide (res = NONE)) as [->|Hn].
    + destruct Hif as (-> & Hif & _). cbn [option_map]. rewrite bd_neq_false. exact Hif.
    + destruct Hif as (-> & -> & Hc & Hf2). cbn [option_map compile_result]. rewrite bd_neq_false. split; congruence.
  - assert (Hf0 : f = 0) by lia. subst f.
    assert (Hf'0 : f' = 0) by (destruct (f' =? 0) eqn:E; [apply N.eqb_eq in E; exact E|lia]). subst f'.
    unfold wLive in Ew. cbn in Ew. injection Ew as <- _ _.
    assert (Hempty : forall x, ~ (x IN domain (FST names) \/ x IN domain (SND names))).
    { intros x Hx. destruct (Hdom x Hx) as [_ Hx2]. cbn [wordLang.max_var] in Hmax.
      rewrite MAX_lt_iff in Hmax. destruct Hmax as [_ Hmax]. unfold wordLang.cutsets_max in Hmax.
      rewrite MAX_lt_iff in Hmax. destruct Hx as [Hx|Hx]; apply domain_toAList in Hx; apply MAX_LIST_In' in Hx; lia. }
    destruct (alloc_IMP_alloc2 ac k lens w names s s1 t res) as (t1 & res1 & Ea & Hif).
    { split; [exact Hev|]. split; [exact H|].
      split; [apply set_ext; intros x; split; [intros Hx; exfalso; apply (Hempty x); left; exact Hx|intros []]|].
      split; [apply set_ext; intros x; split; [intros Hx; exfalso; apply (Hempty x); right; exact Hx|intros []]|].
      exact Hres. }
    rewrite ev_skip, ev_alloc. unfold is_true in Hua. rewrite Hua. cbn [negb].
    unfold stackSem.get_var. rewrite Hg1, Ea.
    exists t1, res1. split; [reflexivity|].
    destruct (decide (res = NONE)) as [->|Hn].
    + destruct Hif as (-> & Hif & _). cbn [option_map]. rewrite bd_neq_false. exact Hif.
    + destruct Hif as (-> & -> & Hc & Hf2). cbn [option_map compile_result]. rewrite bd_neq_false. split; congruence.
Qed.

End AllocCase.

Lemma ev_storeconsts {a c ffi_t} t1 t2 stub (X : stackSem.state a c ffi_t) :
  evaluate (StoreConsts t1 t2 stub, X) =
  if negb (use_store X) then (SOME Error, X) else
  if andb (negb (use_alloc X)) (IS_SOME stub) then (SOME Error, X) else
  if negb (check_store_consts_opt t1 t2 stub (code X)) then (SOME Error, X) else
    store_const_sem t1 t2 X.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Ltac dec_lia := repeat (first [rewrite decide_True by lia | rewrite decide_False by lia]).

Section StoreConstsCase.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t).

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "StoreConsts" *)
Lemma comp_correct_StoreConsts ac r1 r2 ad off ws s : comp_goal ac (wordLang.StoreConsts r1 r2 ad off ws, s).
Proof.
  goal_intro. wev Hev.
  destruct (wordSem.get_var ad s) as [[A|]|] eqn:Ea; try (injection Hev as <- _; congruence).
  destruct (wordSem.get_var off s) as [[O|]|] eqn:Eo; try (injection Hev as <- _; congruence).
  destruct (wordSem.const_addresses A ws (wordSem.mdomain s)) eqn:Eca; cbn [negb] in Hev; [|injection Hev as <- _; congruence].
  cbv zeta in Hev. injection Hev as <- <-.
  unfold post_alloc_conventions in Hpac. cbn [wordLang.every_var wordLang.every_stack_var call_arg_convention] in Hpac.
  apply andb_prop in Hpac as [_ Hconv]. to_prop. subst r1 r2 ad off.
  cbn [comp] in Hcomp. unfold insert_bitmap in Hcomp. cbv zeta in Hcomp. injection Hcomp as <- <- <-.
  pose proof H as HS0. sr_destr HS0.
  (* the bitmap is in place *)
  assert (Hbm : exists xs ys, bitmaps t = xs ++ const_words_to_bitmap ws (LENGTH ws) ++ ys /\ LENGTH xs = n).
  { destruct (proj1 (isPREFIX_iff _ _) Hpre) as [ys Hys]. rewrite (proj1 (append_thm _ _ [])) in Hys.
    rewrite (proj1 (proj2 (append_thm bs bs (const_words_to_bitmap ws (LENGTH ws))))) in Hys.
    exists (TAKE (n - LENGTH (append bs)) (bitmaps t) ++ append bs), ys. split.
    - rewrite <- app_assoc in Hys. rewrite <- !app_assoc, <- Hys. rewrite TAKE_firstn, DROP_skipn. symmetry. apply firstn_skipn.
    - set (L := LENGTH (append bs)) in *. rewrite LENGTH_app', TAKE_firstn. rewrite (LENGTH_length (firstn _ _)), length_firstn.
      rewrite LENGTH_length in Hbs2. lia. }
  destruct Hbm as (xs & ys & Ebm & Exs).
  assert (G2 : FLOOKUP (regs t) 2 = SOME (Word A)) by (apply (state_rel_get_var_imp ac k f f' s t lens 0 2); split; [exact H|]; split; [exact Ea|lia]).
  assert (G3 : FLOOKUP (regs t) 3 = SOME (Word O)) by (apply (state_rel_get_var_imp ac k f f' s t lens 0 3); split; [exact H|]; split; [exact Eo|lia]).
  assert (Hn : n < dimword a).
  { assert (LENGTH (bitmaps t) >= n) by (rewrite Ebm, !LENGTH_app'; lia). lia. }
  exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. rewrite set_clock_add0, ev_seq, ev_inst, inst_const, ev_storeconsts.
  unfold stackSem.set_var. stk_fields. unfold is_true in Hust, Hua. rewrite Hust, Hua. cbn [negb andb IS_SOME].
  unfold check_store_consts_opt. rewrite bd_true' by exact Hsc. cbn [negb].
  unfold store_const_sem.
  assert (Hd : ALL_DISTINCT [0; 1; 2; 3; k; k + 1] = true).
  { apply ALL_DISTINCT_iff. repeat constructor; cbn; intuition lia. }
  rewrite Hd. cbn [negb]. unfold stackSem.get_var. stk_fields. rewrite !FLOOKUP_UPDATE. dec_lia.
  rewrite G2, G3. rewrite w2n_n2w, N.mod_small by exact Hn.
  rewrite Ebm, <- Exs, Hmd, Hmem. rewrite copy_words_correct by (split; [exact Eca|exact Hgd]).
  rewrite Hua.
  eexists; eexists; split; [reflexivity|]. cbn [option_map]. rewrite bd_neq_false.
  unfold wordSem.set_var, wordSem.unset_var, wordSem.set_memory, unset_var, stackSem.set_var, set_memory.
  sr_split; ws_fields; stk_fields; try assumption; try reflexivity.
  - apply wf_insert, wf_insert, wf_delete, wf_delete, Hwf.
  - intros m v Hm. rewrite !lookup_insert, !lookup_delete in Hm.
    rewrite DOMSUB_FLOOKUP_THM, !FLOOKUP_UPDATE.
    destruct (decide (m = 4)) as [->|H4].
    + injection Hm as <-. split; [reflexivity|].
      replace (4 DIV 2) with 2 by reflexivity. rewrite (proj2 (N.ltb_lt 2 k)) by lia. dec_lia. reflexivity.
    + destruct (decide (m = 6)) as [->|H6].
      * injection Hm as <-. split; [reflexivity|].
        replace (6 DIV 2) with 3 by reflexivity. rewrite (proj2 (N.ltb_lt 3 k)) by lia. dec_lia. exact G3.
      * destruct (decide (m = 0)) as [->|H0]; [discriminate|].
        destruct (decide (m = 2)) as [->|H2]; [discriminate|].
        destruct (Hloc m v Hm) as [He Hr]. split; [exact He|].
        pose proof (even_div2 m He) as Em.
        destruct (m / 2 <? k) eqn:Ek; [|exact Hr]. apply N.ltb_lt in Ek. dec_lia. exact Hr.
Qed.

End StoreConstsCase.

Section MoveCase.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t).

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "Move" *)
Lemma comp_correct_Move ac pri moves s : comp_goal ac (wordLang.Move pri moves, s).
Proof.
  goal_intro. wev Hev.
  destruct (ALL_DISTINCT (MAP FST moves)) eqn:Hd; [|injection Hev as <- _; congruence].
  destruct (wordSem.get_vars (MAP SND moves) s) as [vs|] eqn:Egv; injection Hev as <- <-; [|congruence].
  cbn [comp] in Hcomp. injection Hcomp as <- <- <-.
  unfold post_alloc_conventions in Hpac. cbn [wordLang.every_var wordLang.every_stack_var call_arg_convention] in Hpac.
  apply andb_prop in Hpac as [Hpac _]. apply andb_prop in Hpac as [Hpac _]. apply andb_prop in Hpac as [HF HS].
  cbn [wordLang.max_var] in Hmax.
  assert (HeF : forall x, In x (MAP FST moves) -> EVEN x) by (intros x Hx; apply is_phy_var_EVEN, (EVERY_In _ _ _ HF Hx)).
  assert (HeS : forall x, In x (MAP SND moves) -> EVEN x) by (intros x Hx; apply is_phy_var_EVEN, (EVERY_In _ _ _ HS Hx)).
  assert (HbF : forall x, In x (MAP FST moves) -> x < 2 * f' + 2 * k)
    by (intros x Hx; pose proof (MAX_LIST_In' _ x (in_or_app (MAP FST moves) (MAP SND moves) x (or_introl Hx))); lia).
  assert (HbS : forall x, In x (MAP SND moves) -> x < 2 * f' + 2 * k)
    by (intros x Hx; pose proof (MAX_LIST_In' _ x (in_or_app (MAP FST moves) (MAP SND moves) x (or_intror Hx))); lia).
  set (g := fun n : N => n DIV 2).
  set (mvs := MAP (g ## g) moves).
  assert (HevF : is_true (EVERY EVEN (MAP FST moves))) by (unfold is_true; rewrite EVERY_Forall, Forall_forall; exact HeF).
  assert (HevS : is_true (EVERY EVEN (MAP SND moves))) by (unfold is_true; rewrite EVERY_Forall, Forall_forall; exact HeS).
  assert (Hwm : windmill mvs).
  { unfold windmill, mvs. rewrite map_FST_PAIR_MAP. apply ALL_DISTINCT_iff. apply ALL_DISTINCT_iff in Hd.
    apply proofs.NoDup_map_inj_on; [exact Hd|]. intros x y Hx Hy E. apply EVEN_DIV2_INJ.
    split; [apply HeF, Hx|]. split; [apply HeF, Hy|exact E]. }
  pose proof H as HS0. sr_destr HS0.
  set (pm := parmove mvs).
  set (r := fun x : option N => match x with NONE => stackSem.get_var (k + 1) t | SOME i => wordSem.get_var (2 * i) s end).
  assert (Hsome : forall y, In y (MAP SND moves) -> exists w, wordSem.get_var y s = SOME w).
  { intros y Hy. pose proof (IS_SOME_get_vars_EVERY (MAP SND moves) s) as HE. rewrite Egv in HE.
    pose proof (EVERY_In _ _ _ (eq_sym HE) Hy) as Hi. cbv beta in Hi.
    destruct (wordSem.get_var y s) as [w|]; [exists w; reflexivity|discriminate]. }
  assert (HmS : forall y, In (SOME y) (MAP SND pm) -> exists Y, In Y (MAP SND moves) /\ y = Y / 2).
  { intros y Hy. assert (Hm : is_true (MEM (SOME y) (MAP SND pm))) by (apply MEM_iff; exact Hy).
    apply proofs.MEM_MAP_SND_parmove, MEM_iff in Hm. unfold mvs in Hm.
    rewrite map_map in Hm. apply in_map_iff in Hm as ([X Y] & Ey & HXY). cbn in Ey.
    exists Y. split; [apply (in_map SND _ _ HXY)|symmetry; exact Ey]. }
  assert (HmF : forall y, In (SOME y) (MAP FST pm) -> exists X, In X (MAP FST moves) /\ y = X / 2).
  { intros y Hy. assert (Hm : is_true (MEM (SOME y) (MAP FST pm))) by (apply MEM_iff; exact Hy).
    apply proofs.MEM_MAP_FST_parmove, MEM_iff in Hm. unfold mvs in Hm.
    rewrite map_FST_PAIR_MAP in Hm. apply in_map_iff in Hm as (X & Ey & HX).
    exists X. split; [exact HX|symmetry; exact Ey]. }
  destruct (evaluate_wMoveAux_seqsem ac k f f' lens pm s t r) as (t' & E' & H' & HL' & HS').
  { split; [exact H|]. split; [intros; reflexivity|]. split; [intros v Hv; exact Hv|].
    split.
    { rewrite IS_SOME_get_vars_EVERY. unfold is_true. rewrite EVERY_Forall, Forall_forall.
      intros x Hx. apply in_map_iff in Hx as ([y|] & <- & Hy); [|apply filter_In in Hy as [_ Hy]; discriminate].
      apply filter_In in Hy as [Hy _]. destruct (HmS y Hy) as (Y & HY & ->). cbn [THE].
      rewrite <- (even_div2 Y (HeS Y HY)). destruct (Hsome Y HY) as [w ->]. reflexivity. }
    split.
    { pose proof (proofs.parmove_not_use_temp_before_assign mvs Hwm) as Hn. fold pm in Hn.
      destruct (find_index NONE (MAP SND pm) 0) as [i|]; [|exact Logic.I].
      destruct (find_index NONE (MAP FST pm) 0) as [j|]; [|contradiction]. intros Hij. contradiction. }
    split.
    { unfold is_true. rewrite EVERY_Forall, Forall_forall. intros [x y] Hxy. apply bool_decide_spec.
      intros a0 [-> | ->].
      - destruct (HmF a0 (in_map FST _ _ Hxy)) as (X & HX & ->). pose proof (HbF X HX). apply N.Div0.div_lt_upper_bound; lia.
      - destruct (HmS a0 (in_map SND _ _ Hxy)) as (Y & HY & ->). pose proof (HbS Y HY). apply N.Div0.div_lt_upper_bound; lia. }
    apply proofs.ALL_DISTINCT_parmove, Hwm. }
  exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. exists t', NONE. rewrite set_clock_add0.
  unfold wMove. cbv beta iota.
  replace (MAP (fun '(x, y) => (x DIV 2, y DIV 2)) moves) with mvs by (unfold mvs; apply map_ext; intros [x y]; reflexivity).
  fold pm.
  replace (MAP (fun '(x, y) => (format_var k x, format_var k y)) pm) with (MAP (format_var k ## format_var k) pm)
    by (apply map_ext; intros [x y]; reflexivity).
  split; [exact E'|]. cbn [option_map]. rewrite bd_neq_false.
  replace (wordSem.set_vars (MAP FST moves) vs s) with
    (wordSem.set_vars (MAP (fun x => 2 * THE x) (FILTER IS_SOME (MAP FST (REVERSE pm))))
       (MAP THE (MAP (seqsem pm r) (FILTER IS_SOME (MAP FST (REVERSE pm))))) s); [exact H'|].
  unfold wordSem.set_vars. f_equal.
  set (F0 := FILTER IS_SOME (MAP FST pm)).
  assert (HF0 : FILTER IS_SOME (MAP FST (REVERSE pm)) = REVERSE F0) by (unfold F0; rewrite map_rev, proofs.filter_rev; reflexivity).
  rewrite HF0, !map_rev.
  assert (HdF0 : is_true (ALL_DISTINCT F0)) by (apply proofs.ALL_DISTINCT_parmove, Hwm).
  rewrite alist_insert_REVERSE.
  2:{ split; [|rewrite !LENGTH_length, !length_map; reflexivity].
      apply ALL_DISTINCT_iff. apply ALL_DISTINCT_iff in HdF0. apply proofs.NoDup_map_inj_on; [exact HdF0|].
      intros x y Hx Hy E. unfold F0 in Hx, Hy. apply filter_In in Hx as [_ Hx], Hy as [_ Hy].
      destruct x, y; try discriminate. cbn [THE] in E. f_equal. lia. }
  (* the keys *)
  assert (HK : MAP (fun x => 2 * THE x) F0 = MAP THE (FILTER IS_SOME (MAP FST (parmove moves)))).
  { unfold F0, pm, mvs, g. apply TIMES2_DIV2_lemma. split; [exact Hd|]. split; assumption. }
  rewrite HK.
  (* the values *)
  assert (HV : MAP THE (MAP (seqsem pm r) F0) =
               MAP (fun x => THE (wordSem.get_var (THE (ALOOKUP moves (THE x))) s)) (FILTER IS_SOME (MAP FST (parmove moves)))).
  { transitivity (MAP THE (MAP (parsem (MAP (SOME ## SOME) mvs) r) F0)).
    { f_equal. apply map_ext_in. intros x Hx. unfold F0 in Hx. apply filter_In in Hx as [_ Hx].
      pose proof (proofs.parmove_correct mvs Hwm r x Hx) as Hc. fold pm in Hc. rewrite Hc. f_equal.
      apply map_ext. intros [p q]. reflexivity. }
    unfold F0, pm, mvs, g. rewrite parsem_parmove_DIV2_lemma by (split; [exact Hd|]; split; assumption).
    rewrite map_map. apply map_ext_in. intros x Hx. apply filter_In in Hx as [Hx Hs].
    destruct x as [z|]; [|discriminate]. cbv beta.
    assert (Hz : is_true (MEM z (MAP FST moves))) by (apply proofs.MEM_MAP_FST_parmove, MEM_iff; exact Hx).
    apply MEM_iff, in_map_iff in Hz as ([z' y] & Ez & Hzy). cbn in Ez. subst z'.
    rewrite (proofs.parsem_in _ _ (SOME z) (SOME y)).
    - cbn [THE option_map]. rewrite (ALOOKUP_ALL_DISTINCT_MEM moves z y) by (split; [exact Hd|apply MEM_iff; exact Hzy]).
      cbn [THE]. unfold r. rewrite <- (even_div2 y (HeS y (in_map SND _ _ Hzy))). reflexivity.
    - rewrite map_map. apply ALL_DISTINCT_iff in Hd. replace (List.map (fun x0 => fst ((SOME ## SOME) x0)) moves) with (List.map SOME (List.map fst moves))
        by (rewrite map_map; reflexivity).
      apply proofs.NoDup_map_inj_on; [exact Hd|intros p q _ _ Epq; injection Epq; auto].
    - apply (in_map (SOME ## SOME) _ _ Hzy). }
  rewrite HV. apply alist_insert_get_vars.
  split; [exact Hd|]. split; [exact Egv|]. split; [apply proofs.ALL_DISTINCT_parmove, Hd|]. split; [exact Hwf|].
  split; [intros x Hx; apply proofs.MEM_MAP_FST_parmove, Hx|].
  intros x y [Hxy Hne]. apply (proofs.parmove_preserves_moves moves x y). split; [exact Hd|]. split; [exact Hxy|exact Hne].
Qed.

End MoveCase.

Lemma ev_return {a c ffi_t} r (X : stackSem.state a c ffi_t) :
  evaluate (Return r, X) =
  match stackSem.get_var r X with SOME (Loc l1 l2) => (SOME (Result (Loc l1 l2)), X) | _ => (SOME Error, X) end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma get_vars_EL' {a C F} (s : wordSem.state a C F) : forall ls ys i,
  wordSem.get_vars ls s = SOME ys -> i < LENGTH ys -> wordSem.get_var (EL i ls) s = SOME (EL i ys).
Proof.
  intros ls ys i H Hi. pose proof (dec_clock.get_vars_length_lemma _ _ _ H) as HL.
  destruct (get_vars_EL s ls ys i H) as (v & H1 & H2); [rewrite !LENGTH_length in *; lia|].
  unfold wordSem.get_var. rewrite H2. f_equal. rewrite EL_nth'. symmetry. apply nth_error_nth, H1.
Qed.

Section ReturnCase.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t).

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "Return" *)
Lemma comp_correct_Return ac r ms s : comp_goal ac (wordLang.Return r ms, s).
Proof.
  goal_intro. wev Hev.
  destruct (wordSem.get_var r s) as [[w|l1 l2]|] eqn:Eg; try (injection Hev as <- _; congruence).
  destruct (wordSem.get_vars ms s) as [ys|] eqn:Egv; [|injection Hev as <- _; congruence].
  injection Hev as <- <-.
  unfold post_alloc_conventions in Hpac. cbn [wordLang.every_var wordLang.every_stack_var call_arg_convention] in Hpac.
  apply andb_prop in Hpac as [Hpac Hconv]. apply andb_prop in Hpac as [Hpac _]. apply andb_prop in Hpac as [Hr _].
  apply bool_decide_spec in Hconv. apply is_phy_var_EVEN in Hr.
  pose proof (dec_clock.get_vars_length_lemma _ _ _ Egv) as HLys.
  cbn [wordLang.max_var MAX_LIST] in Hmax. rewrite MAX_lt_iff in Hmax. destruct Hmax as [Hmr Hmms].
  rewrite Hconv, MAX_LIST_GENLIST_evens2 in Hmms.
  cbn [comp] in Hcomp. destruct (wReg1 r (k, (f, f'))) as [xs x] eqn:Ew. injection Hcomp as <- <- <-.
  destruct (evaluate_wStackLoad_wReg1 ac k f f' r xs x s t lens (Loc l1 l2)) as (t1 & E1 & Hc1 & HT1 & HL1 & HS1 & HB1 & HR1 & _ & G1);
    [split; [exact Ew|]; split; [exact Hr|]; split; [exact Eg|exact H]|].
  pose proof HT1 as HS0. sr_destr HS0.
  assert (Hff0 : f = 0 /\ f' = 0 \/ f = f' + 1) by (destruct (f' =? 0) eqn:E; [apply N.eqb_eq in E; lia|lia]).
  set (nsr := num_stack_ret k ms).
  assert (Hnsr : nsr <= f) by (unfold nsr, num_stack_ret; lia).
  exists 0. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. rewrite set_clock_add0, evaluate_wStackLoad_seq, ev_seq, E1.
  rewrite evaluate_SeqStackFree by (split; [exact Hus|lia]).
  rewrite ev_seq, ev_stackfree. unfold is_true in Hus. rewrite Hus. cbn [negb].
  unfold skip_free. rewrite (proj2 (N.ltb_ge _ _)) by lia.
  rewrite ev_return. unfold stackSem.get_var in G1 |- *. stk_fields. rewrite G1.
  eexists; eexists; split; [reflexivity|]. cbn [option_map compile_result]. rewrite bd_neq_false.
  replace (LENGTH ys - (k - 1)) with nsr by (unfold nsr, num_stack_ret; lia).
  split.
  - unfold wordSem.flush_state. sr_split; ws_fields; stk_fields; try assumption; try lia; try reflexivity; try apply wf_LN.
    + unfold stack_size_rel in *. destruct Hssr as (_ & Hl & Hm). split; [intros C; lia|]. split; [exact Hl|].
      intros sm Hsm. destruct (Hm sm Hsm) as (Hm1 & Hm2 & ss & Hss & Ess). split; [lia|]. split; [reflexivity|].
      exists ss. split; [exact Hss|lia].
    + replace (stack_space t1 + (f - nsr) + nsr) with (stack_space t1 + f) by lia. rewrite DROP_0_eq, N.add_0_r in *.
      rewrite DROP_DROP_EQ in Hsr. replace (f + stack_space t1) with (stack_space t1 + f) in Hsr by lia. exact Hsr.
    + intros n0 v Hn0. rewrite lookup_LN in Hn0. discriminate.
  - intros i Hi. assert (HEi : EL i ms = 2 * (i + 1)).
    { rewrite Hconv, EL_GENLIST_N by lia. reflexivity. }
    pose proof (get_vars_EL' s ms ys i Egv Hi) as Gi. rewrite HEi in Gi. unfold wordSem.get_var in Gi.
    destruct (Hloc _ _ Gi) as [_ HRi]. rewrite mul2_div2 in HRi.
    destruct (i + 1 <? k) eqn:Eik; [exact HRi|]. apply N.ltb_ge in Eik. destruct HRi as [HRi HRi2].
    assert (Hf1 : f = f' + 1) by lia.
    rewrite N.add_0_r, oEL_TAKE_lt, oEL_DROP in HRi by lia. stk_fields. rewrite oEL_DROP. rewrite <- HRi. f_equal.
    unfold nsr, num_stack_ret. lia.
Qed.

End ReturnCase.

Lemma ev_call_none {a c ffi_t} dest (X : stackSem.state a c ffi_t) :
  evaluate (Call NONE dest NONE, X) =
  match find_code dest (regs X) (code X) with
  | NONE => (SOME Error, X)
  | SOME prog0 =>
      if (clock X =? 0)%N then (SOME TimeOut, empty_env X) else
        match fix_clock (dec_clock X) (evaluate (prog0, dec_clock X)) with
        | (res, s) => if bad_fun_return res then (SOME Error, s) else (res, s)
        end
  end.
Proof.
  rewrite evaluate_eqn. cbn [evaluate_body]. destruct (find_code dest (regs X) (code X)); [|reflexivity].
  rewrite bd_true' by reflexivity. reflexivity.
Qed.

Lemma ev_stacksetsize {a c ffi_t} r (X : stackSem.state a c ffi_t) :
  evaluate (StackSetSize r, X) =
  if negb (use_stack X) then (SOME Error, X) else
  match stackSem.get_var r X with
  | SOME (Word w) =>
      if (LENGTH (stackSem.stack X) <=? w2n w)%N then (SOME Error, empty_env X)
      else (NONE, stackSem.set_var r (Word (word_lsl w (word_shift a))) (set_stack_space (w2n w) X))
  | _ => (SOME Error, X)
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma ev_raise {a c ffi_t} r (X : stackSem.state a c ffi_t) :
  evaluate (Raise r, X) =
  match stackSem.get_var r X with SOME (Loc l1 l2) => (SOME (Exception (Loc l1 l2)), X) | _ => (SOME Error, X) end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma dec_clock_set_clock1 {a c ffi_t} (t : stackSem.state a c ffi_t) : dec_clock (set_clock (clock t + 1) t) = t.
Proof. unfold dec_clock. stk_fields. replace (clock t + 1 - 1) with (clock t) by lia. destruct t; reflexivity. Qed.

Section RaiseCase.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N * c) ffi_t) (t : stackSem.state a c ffi_t).

(*! HOL "cakeml/compiler/backend/proofs/word_to_stackProofScript.sml" "comp_correct" 5756 case "Raise" *)
Lemma comp_correct_Raise ac v s : comp_goal ac (wordLang.Raise v, s).
Proof.
  goal_intro. wev Hev.
  destruct (wordSem.get_var v s) as [w|] eqn:Eg; [|injection Hev as <- _; congruence].
  destruct (wordSem.jump_exc s) as [[s' [l1 l2]]|] eqn:Ej; [|injection Hev as <- _; congruence].
  injection Hev as <- <-.
  unfold post_alloc_conventions in Hpac. cbn [wordLang.every_var wordLang.every_stack_var call_arg_convention] in Hpac.
  apply andb_prop in Hpac as [_ Hv2]. apply N.eqb_eq in Hv2. subst v.
  unfold wordSem.jump_exc in Ej. destruct (wordSem.handler s <? LENGTH (wordSem.stack s)) eqn:Eh; [|discriminate].
  apply N.ltb_lt in Eh.
  destruct (LASTN (wordSem.handler s + 1) (wordSem.stack s)) as [|[m e0 e [[n0 [l1' l2']]|]] xs] eqn:EL;
    try discriminate. injection Ej as <- -> ->.
  cbn [comp] in Hcomp. injection Hcomp as <- <- <-.
  pose proof H as HS0. sr_destr HS0.
  destruct Hsr as (Hsrt & astack & Habs & Hhnd & Hrel).
  rewrite N.add_0_r, DROP_DROP_EQ in Habs.
  assert (Hh : FLOOKUP (store t) Handler = SOME (Word (n2w (LENGTH (stackSem.stack t) - handler_val (LASTN (wordSem.handler s + 1) astack))))).
  { apply Hhnd. split; [exact Eh|]. rewrite <- LASTN_HD by lia. rewrite EL. reflexivity. }
  assert (Hse : SORTED (fun x y => FST x > FST y) e).
  { pose proof (EVERY_IMP_EVERY_LASTN _ _ _ _ (conj Hsrt EL)) as HE. cbn [EVERY] in HE.
    apply andb_prop in HE as [HE _]. apply bool_decide_spec in HE. exact HE. }
  destruct (stack_rel_raise (f + stack_space t) (stackSem.stack t) (wordSem.handler s) (wordSem.stack s) e m e0 n0 l1 l2 xs
              (bitmaps t) lens astack k) as (ex & payload & HLA & H3L & H3hv & HEL1 & HEL2 & Hrel' & Habs').
  { split; [lia|]. split; [lia|]. split; [exact Hse|]. split; [exact EL|]. split; [exact Habs|exact Hrel]. }
  assert (He : FST (wordSem.env_to_list (fromAList e) (K I)) = e).
  { destruct (wordSem.env_to_list (fromAList e) (K I)) as [l' orc] eqn:Een. cbn [FST fst].
    apply env_to_list_K_I_IMP in Een as (Hs' & _ & Hperm').
    apply SORTED_FST_PERM_IMP_ALIST_EQ; auto. }
  rewrite He in Hrel', Habs'.
  set (HV := handler_val (LASTN (wordSem.handler s + 1) astack)) in *.
  assert (HVle : HV <= LENGTH (stackSem.stack t) - (f + stack_space t)).
  { pose proof (abs_stack_len _ _ _ _ _ (wordSem.handler s + 1) Habs) as Hl. rewrite LENGTH_DROP' in Hl. exact Hl. }
  set (L := LENGTH (stackSem.stack t)) in *.
  exists 1. split; [apply no_more; [exact BillClock|cbn [bill escaping];lia]|]. rewrite ev_call_none. stk_fields. cbn [find_code]. rewrite Hraise.
  rewrite (proj2 (N.eqb_neq _ _)) by lia. rewrite dec_clock_set_clock1, fix_clock_evaluate, raise_stub_F.
  unfold is_true in Hus, Hust.
  rewrite ev_seq, ev_get, Hust. cbn [negb]. rewrite Hh.
  rewrite ev_seq, ev_stacksetsize. unfold stackSem.set_var, stackSem.get_var. stk_fields. rewrite Hus. cbn [negb].
  rewrite FLOOKUP_UPDATE, decide_True by reflexivity. rewrite w2n_n2w, N.mod_small by lia.
  rewrite (proj2 (N.leb_gt _ _)) by lia.
  rewrite ev_seq, ev_skip.
  rewrite ev_seq, ev_stackload. unfold stackSem.set_var. stk_fields. rewrite Hus. cbn [negb].
  rewrite (proj2 (N.ltb_lt _ _)) by lia.
  rewrite ev_seq, ev_set. unfold stackSem.set_var, stackSem.get_var. stk_fields. rewrite Hust. cbn [negb].
  rewrite FLOOKUP_UPDATE, decide_True by reflexivity.
  rewrite ev_seq, ev_stackload. unfold stackSem.set_var, stackSem.set_store. stk_fields. rewrite Hus. cbn [negb].
  rewrite (proj2 (N.ltb_lt _ _)) by lia.
  rewrite ev_seq, ev_stackfree. unfold stackSem.set_var. stk_fields. rewrite Hus. cbn [negb].
  rewrite (proj2 (N.ltb_ge _ _)) by lia.
  rewrite ev_raise. unfold stackSem.get_var. stk_fields. rewrite FLOOKUP_UPDATE, decide_True by reflexivity.
  replace (L - HV + 1) with (L - HV + 1) by reflexivity. rewrite HEL1.
  cbn [bad_fun_return].
  eexists; eexists; split; [reflexivity|]. cbn [option_map compile_result]. rewrite bd_neq_false.
  exists e0, e.
  split; [|split; [reflexivity|]].
  2:{ stk_fields. rewrite !FLOOKUP_UPDATE. dec_lia.
      apply (state_rel_get_var_imp ac k f f' s t lens 0 1). split; [exact H|]. split; [exact Eg|lia]. }
  pose proof (stack_rel_aux_LENGTH _ _ _ _ Hrel') as HLr'. rewrite !LENGTH_cons' in HLr'.
  unfold HV in *. rewrite HLA in *.
  destruct payload as [bits fr]. cbn [handler_val] in *.
  unfold push_locals. sr_split; ws_fields; stk_fields; try assumption; try reflexivity; try apply wf_LN.
  - rewrite Hstore, DOMSUB_FUPDATE. reflexivity.
  - rewrite FDOM_FUPDATE. apply IN_INSERT. left; reflexivity.
  - lia.
  - unfold stack_size_rel in *. destruct Hssr as (_ & Hl & Hm). split; [intros C; lia|]. split; [exact Hl|].
    intros sm Hsm. destruct (Hm sm Hsm) as (Hm1 & Hm2 & ss & Hss & Ess). split; [lia|]. split; [reflexivity|].
    destruct (stack_max.LASTN_stack_size_SOME (wordSem.handler s + 1) (wordSem.stack s) (StackFrame m e0 e (SOME (n0, (l1, l2))) :: xs) ss) as (y & Hy & _);
      [split; [exact EL|]; split; [exact Hss|lia]|].
    change (wordSem.stack_size (StackFrame m e0 e (SOME (n0, (l1, l2))) :: xs))
      with (OPTION_MAP2 N.add (OPTION_MAP (N.add 3) m) (wordSem.stack_size xs)) in Hy.
    change (wordSem.stack_size (StackFrame m e0 e NONE :: xs))
      with (OPTION_MAP2 N.add m (wordSem.stack_size xs)).
    pose proof (stack_rel_aux_stack_size _ _ _ _ Hrel') as Hz.
    change (wordSem.stack_size (StackFrame m e0 e NONE :: xs))
      with (OPTION_MAP2 N.add m (wordSem.stack_size xs)) in Hz.
    destruct m as [mv|]; [|discriminate]. destruct (wordSem.stack_size xs) as [z|]; [|discriminate].
    rewrite om_some, om2_some in Hy. rewrite om2_some in Hz |- *. cbn [the] in Hz. cbn [handler_val] in Hz.
    eexists; split; [reflexivity|]. lia.
  - split.
    { pose proof (EVERY_IMP_EVERY_LASTN _ _ _ _ (conj Hsrt EL)) as HE. cbn [EVERY] in HE |- *.
      apply andb_prop in HE as [HE1 HE2]. rewrite HE2, andb_true_r. apply bool_decide_spec in HE1. apply bool_decide_spec. exact HE1. }
    exists ((NONE, (bits, fr)) :: LASTN (wordSem.handler s) astack). split.
    { rewrite DROP_0_eq, N.add_0_r. exact Habs'. }
    split; [|exact Hrel'].
    intros [Hn0 Hhf]. rewrite FLOOKUP_UPDATE, decide_True by reflexivity. f_equal.
    rewrite LENGTH_cons' in Hn0, Hhf.
    destruct (N.eq_dec (n0 + 1) (LENGTH xs + 1)) as [En|En].
    + exfalso. rewrite En, N.sub_diag in Hhf. rewrite EL_0' in Hhf. discriminate.
    + replace (LENGTH xs + 1 - (n0 + 1)) with (LENGTH xs - (n0 + 1) + 1) in Hhf by lia.
      rewrite EL_nth' in Hhf. replace (N.to_nat (LENGTH xs - (n0 + 1) + 1)) with (Datatypes.S (N.to_nat (LENGTH xs - (n0 + 1)))) in Hhf by lia.
      cbn [nth] in Hhf. rewrite <- EL_nth' in Hhf.
      rewrite HEL2 by (split; [lia|exact Hhf]).
      rewrite !LASTN_cons_le by lia. reflexivity.
  - intros n1 v1 Hn1. rewrite lookup_LN in Hn1. discriminate.
Qed.

End RaiseCase.

Lemma isPREFIX_LENGTH' {A} `{EqDecision A} (l1 l2 : list A) : is_true (isPREFIX l1 l2) -> LENGTH l1 <= LENGTH l2.
Proof. intros Hp. apply isPREFIX_iff in Hp as [l ->]. rewrite LENGTH_app'. lia. Qed.

Lemma set_clock_set_clock {a c ffi_t} X Y (t : stackSem.state a c ffi_t) : set_clock Y (set_clock X t) = set_clock Y t.
Proof. destruct t; reflexivity. Qed.

