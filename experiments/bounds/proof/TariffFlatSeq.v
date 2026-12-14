(** Quantitative adaptation of Galette stack_to_labProof at the pinned revision. See stack.py. *)
From Galette Require Import Base Classical.
From Stdlib Require Import Setoid.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.examples.machine_code.hoare_triple Require Import set_sep.
From Galette.HOL.src.finite_maps Require Import finite_map alist sptree.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.HOL.src.floating_point Require Import binary_ieee machine_ieee.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.semantics Require fpSem.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.encoders.asm Require asmSem.
From Galette.cakeml.compiler.backend Require Import backend_common labLang.
From Galette.cakeml.compiler.backend.semantics Require Import labSem labProps.
From Galette.cakeml.compiler.backend Require Import stack_to_lab.
From Galette.cakeml.compiler.backend Require Import stackLang.
From Galette.cakeml.compiler.backend Require wordLang stack_alloc stack_remove stack_names
  stack_rawcall data_to_word bvl_to_bvi.
From Galette.cakeml.compiler.backend.semantics Require wordSem targetSem backendProps.
From Galette.cakeml.compiler.backend.semantics Require Import stackSem stackProps.
From Galette.cakeml.compiler.backend.proofs Require stack_allocProof stack_removeProof
  stack_namesProof stack_rawcallProof word_gcFunctions.
From Galette.cakeml.compiler.backend.proofs Require lab_filterProof.
Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
  mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


From Candidate Require Import FlattenSupport.
From Candidate Require Import TariffStackPrice.
From Candidate Require Import TariffFlatLeaf.
Section FlattenCorrect.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.
Ltac len_tac :=
  timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
                                rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
  cbn [pc upd_pc set_pc labSem.code FST fst];
  match goal with
  | |- code_installed ?P ?L ?C =>
      match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
  end.

Ltac post_split :=
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac money_intro :=
  let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
  let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
  intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *; pose proof (evaluate_clock _ _ _ _ He) as StepClock.

Ltac tiny := apply small; [assumption|cbn [units];lia].
Lemma budget_Seq c1 c2 s :
  (forall y, eval_lt y (Seq c1 c2, s) -> Charged y) -> Charged (Seq c1 c2, s).
Proof.
  intros IH. money_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
  rewrite fix_clock_evaluate in He.
  destruct (evaluate (c1, s)) as [res1 s1] eqn:E1.
  cbn [call_args] in Hca. apply Bool.andb_true_iff in Hca as [Hca1 Hca2].
  cbn [flatten] in Hci.
  destruct (flatten false c1 n l cs bs) as [xs [nr1 m1]] eqn:F1.
  destruct (flatten false c2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
  assert (Hlt1 : eval_lt (c1, s) (Seq c1 c2, s)) by (right; cbn [fst snd psize]; split; [reflexivity|lia]).
  assert (Hci1 : code_installed (pc t1) (append xs) (labSem.code t1) /\
                 code_installed (pc t1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) (append ys) (labSem.code t1) /\
                 LENGTH (FILTER (negb ∘ is_Label) (append (FST (if t then
                     (Append (Append xs (List [Label n 1 0])) ys, (nr1 || nr2, m2))
                   else (Append xs ys, (nr1 || nr2, m2)))))) =
                 LENGTH (FILTER (negb ∘ is_Label) (append xs)) + LENGTH (FILTER (negb ∘ is_Label) (append ys))).
  { destruct t; cbn [FST fst] in Hci |- *; rewrite ?append_Append, ?append_List in Hci |- *;
      rewrite <- ?app_assoc in Hci |- *; cbn [app] in Hci |- *;
      apply code_installed_append_imp in Hci as [Hx Hy]; (split; [exact Hx|]);
      [cbn [code_installed is_Label] in Hy; destruct Hy as [_ Hy]|];
      (split; [exact Hy|]); rewrite LENGTH_FILTER_app; [rewrite LENGTH_FILTER_cons_lab by reflexivity|]; reflexivity. }
  destruct Hci1 as (Hx & Hy & Hlen).
  destruct res1 as [x|].
  - injection He as <- <-.
    destruct (IH _ Hlt1 false (SOME x) s1 n l cs bs t1 E1 Hr Hs Hca1 ltac:(cbn [fst snd]; rewrite F1; exact Hx) Hev)
      as (ck & t2 & Billck & Hp).
    exists ck, t2. split; [intros m W T; cbn [depth units] in W |- *; specialize (Billck m ltac:(cbn [fst];lia) T); cbn [fst snd] in Billck;lia|]. cbn [fst snd] in Hp. rewrite F1 in Hp. eapply post_lines; [discriminate|exact Hp].
  - destruct (IH _ Hlt1 false NONE s1 n l cs bs t1 E1 ltac:(discriminate) Hs Hca1 ltac:(cbn [fst snd]; rewrite F1; exact Hx) Hev)
      as (ck & t2 & Billck & Hp1).
    cbn [fst snd] in Hp1. rewrite F1 in Hp1. cbn [FST fst] in Hp1. pose proof Hp1 as Hp1'.
    cbn [fc_post halt_view OPTION_MAP] in Hp1'.
    destruct Hp1' as (_ & F1' & F2' & F3' & F4' & F5' & Hpre & Hpc & Hs1).
    pose proof (evaluate_clock c1 s NONE s1 E1) as Hc1.
    assert (Hlt2 : eval_lt (c2, s1) (Seq c1 c2, s)).
    { destruct (N.eq_dec (clock s1) (clock s)) as [Ec|Ec];
        [right; cbn [fst snd psize]; split; [exact Ec|lia]|left; cbn [snd]; lia]. }
    assert (Hci2 : code_installed (pc t2) (append ys) (labSem.code t2)).
    { rewrite Hpc. exact (code_installed_isPREFIX _ _ _ _ (conj Hy Hpre)). }
    assert (Hev2 : EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t2))) (cs ++ bs ++ [0])).
    { exact (every_is_some_loc_to_pc_prefix n _ _ _ (conj Hev Hpre)). }
    rewrite <- F1', <- F2', <- F3', <- F4', <- F5' in Hca2.
    destruct (IH _ Hlt2 false r s2 n m1 cs bs t2 He Hr Hs1 Hca2 ltac:(cbn [fst snd]; rewrite F2; exact Hci2) Hev2)
      as (ck' & t3 & Billck' & Hp2).
    cbn [fst snd] in Hp2. rewrite F2 in Hp2. cbn [FST fst] in Hp2.
    exists (ck + ck'), t3. split; [eapply seq_pay; [exact He|exact Billck|exact Billck']|]. eapply post_trans; [exact Hp1|exact Hp2|]. cbn [fst flatten]. rewrite F1, F2. exact Hlen.
Qed.



End FlattenCorrect.
