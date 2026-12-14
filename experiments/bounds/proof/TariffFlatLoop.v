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
Lemma budget_Loop c1 s :
  (forall y, eval_lt y (Loop c1, s) -> Charged y) -> Charged (Loop c1, s).
Proof.
  intros IH. money_intro. pose proof He as He0. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
  rewrite fix_clock_evaluate in He. unfold STOP in He.
  destruct (evaluate (c1, s)) as [res s1] eqn:E1.
  cbn [call_args] in Hca.
  cbn [flatten] in Hci |- *.
  destruct (flatten false c1 n (l + 2) (l :: cs) ((l + 1) :: bs)) as [xs [nr1 m1]] eqn:F1.
  cbn [FST fst] in Hci |- *. rewrite ?append_Append, ?append_List in Hci |- *.
  rewrite <- ?app_assoc in Hci |- *. cbn [app] in Hci |- *.
  assert (Hci_all : True -> code_installed (pc t1) (Label n l 0 :: append xs ++
            [LabAsm (Jump (Lab n l)) (n2w 0) [] 0; Label n (l + 1) 0]) (labSem.code t1)) by (intros _; exact Hci).
  ci_split.
  assert (Hlt1 : eval_lt (c1, s) (Loop c1, s)) by (right; cbn [fst snd psize]; split; [reflexivity|lia]).
  match goal with
  | H1 : loc_to_pc n l _ = SOME ?P1, H2 : loc_to_pc n (l + 1) _ = SOME ?P2 |- _ =>
      rename H1 into Ll; rename H2 into Ll1
  end.
  assert (Hev1 : EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1))) ((l :: cs) ++ ((l + 1) :: bs) ++ [0])).
  { unfold is_true in *. rewrite EVERY_Forall in Hev |- *. cbn [app]. constructor; [rewrite Ll; reflexivity|].
    apply Forall_app in Hev as [Hc Hbs]. apply Forall_app; split; [exact Hc|].
    constructor; [rewrite Ll1; reflexivity|exact Hbs]. }
  destruct (IH _ Hlt1 false res s1 n (l + 2) (l :: cs) ((l + 1) :: bs) t1 E1
              ltac:(intros ->; destruct (cont_loop (SOME Error)) eqn:X; [discriminate X|];
                    injection He as <- <-; exact (Hr eq_refl))
              Hs Hca ltac:(cbn [fst]; rewrite F1; ci_at) Hev1) as (ck & t2 & Billck & Hp).
  cbn [fst] in Hp. rewrite F1 in Hp. cbn [FST fst] in Hp.
  match goal with
  | H : asm_fetch_aux _ _ = SOME (LabAsm (Jump (Lab n l)) _ _ _) |- _ => rename H into Hjmp
  end.
  destruct (cont_loop res) eqn:Ecl.
  - (* the loop continues *)
    assert (J : (forall ck1, labSem.evaluate (labSem.set_clock (labSem.clock t1 + ck + ck1) t1) =
                             labSem.evaluate (labSem.set_clock (labSem.clock t2 + ck1) t2)) /\
                len_reg t2 = len_reg t1 /\ ptr_reg t2 = ptr_reg t1 /\ len2_reg t2 = len2_reg t1 /\
                ptr2_reg t2 = ptr2_reg t1 /\ link_reg t2 = link_reg t1 /\
                isPREFIX (labSem.code t1) (labSem.code t2) /\ state_rel s1 t2 /\
                asm_fetch_aux (pc t2) (labSem.code t2) = SOME (LabAsm (Jump (Lab n l)) (n2w 0) [] 0)).
    { apply cont_loop_IMP in Ecl. destruct Ecl as [->| ->].
      - cbn [fc_post halt_view OPTION_MAP] in Hp. destruct Hp as (A & B & C & D & E & F & G & Hpc & Hs1).
        repeat (split; [assumption|]).
        rewrite Hpc. exact (afa_isPREFIX _ _ _ _ (conj Hjmp G)).
      - cbn [fc_post halt_view OPTION_MAP result_view] in Hp. rewrite find_lab_cons_0 in Hp.
        destruct Hp as (A & B & C & D & E & F & G & Hs1 & Hj). cbn [code_installed is_Label] in Hj.
        repeat (split; [assumption|]). exact (proj1 Hj). }
    destruct J as (Hev2 & R1 & R2 & R3 & R4 & R5 & Hpre & Hs1 & Hj).
    pose proof (sr_clock _ _ Hs1) as Hc2.
    destruct (clock s1 =? 0) eqn:Ec0.
    + injection He as <- <-. apply N.eqb_eq in Ec0. exists ck, t2. split; [apply loop_entry;exact Billck|]. cbn [fc_post halt_view OPTION_MAP result_view].
      post_split; try assumption. split; [|lia]. sr_destruct Hs1. lab_cbn. stk_fields. exact Hffi.
    + apply N.eqb_neq in Ec0.
      pose proof (evaluate_clock c1 s res s1 E1) as Hc1.
      assert (Hlt2 : eval_lt (Loop c1, dec_clock s1) (Loop c1, s)) by (left; cbn [snd clock dec_clock set_clock]; lia).
      set (t1' := upd_pc (pc t1) (labSem.dec_clock t2)).
      assert (Hs1' : state_rel (dec_clock s1) t1') by (apply state_rel_with_pc, state_rel_dec_clock, Hs1).
      assert (Ll' : loc_to_pc n l (labSem.code t2) = SOME (pc t1)) by exact (loc_to_pc_isPREFIX _ _ _ _ _ (conj Ll Hpre)).
      destruct (IH _ Hlt2 false r s2 n l cs bs t1' He Hr Hs1'
                  ltac:(cbn [fst call_args]; subst t1'; cbn [upd_pc set_pc labSem.dec_clock labSem.set_clock
                          ptr_reg len_reg ptr2_reg len2_reg link_reg]; rewrite R1, R2, R3, R4, R5; exact Hca)
                  ltac:(cbn [fst flatten]; rewrite F1; cbn [FST fst]; rewrite ?append_Append, ?append_List;
                        rewrite <- ?app_assoc; cbn [app]; subst t1'; cbn [pc upd_pc set_pc labSem.code labSem.dec_clock labSem.set_clock];
                        exact (code_installed_isPREFIX _ _ _ _ (conj (Hci_all Logic.I) Hpre)))
                  ltac:(subst t1'; exact (every_is_some_loc_to_pc_prefix _ _ _ _ (conj Hev Hpre))))
        as (ck3 & t3 & Billck3 & Hp3).
      cbn [fst flatten] in Hp3. rewrite F1 in Hp3. cbn [FST fst] in Hp3.
      rewrite ?append_Append, ?append_List in Hp3. rewrite <- ?app_assoc in Hp3. cbn [app] in Hp3.
      exists (ck + ck3), t3. split; [eapply loop_pay; [exact Ec0|exact He|exact Billck|exact Billck3]|].
      apply (post_step _ _ _ t1' _ _ _ _ (Label n l 0 :: append xs ++
               [LabAsm (Jump (Lab n l)) (n2w 0) [] 0; Label n (l + 1) 0]) _ _ _); [| exact Hp3 | | | | | | |].
      * intros K. rewrite Hev2. subst t1'. apply (jump_taken0 t2 n l (n2w 0) [] 0); [lia|exact Hj|exact Ll'].
      * exact R1.
      * exact R2.
      * exact R3.
      * exact R4.
      * exact R5.
      * exact Hpre.
      * reflexivity.
  - (* the loop exits *)
    injection He as <- <-.
    destruct res as [x|]; [|discriminate Ecl].
    destruct x as [w|w|k|k|w| |f|]; cbn [exit_loop cont_loop] in Ecl |- *.
    + exists ck, t2. split; [apply loop_entry;exact Billck|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
    + exists ck, t2. split; [apply loop_entry;exact Billck|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
    + destruct (k =? 0) eqn:Ek.
      * apply N.eqb_eq in Ek; subst k. exists ck, t2. split; [apply loop_entry;exact Billck|].
        cbn [fc_post halt_view OPTION_MAP result_view] in Hp |- *.
        rewrite find_lab_cons_0 in Hp. destruct Hp as (A & B & C & D & E & F & G & _ & Hw).
        pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Ll1 G)) as Ll1'.
        destruct (Hw _ Ll1') as [Hw1 Hw2].
        post_split; try assumption. split; [|exact Hw2]. rewrite <- Hw1. len_tac.
      * exists ck, t2. split; [apply loop_entry;exact Billck|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
        cbn [OPTION_MAP result_view]. f_equal. f_equal.
        apply N.eqb_neq in Ek. replace k with ((k - 1) + 1) at 2 by lia. rewrite find_lab_cons_S. reflexivity.
    + apply N.eqb_neq in Ecl.
      exists ck, t2. split; [apply loop_entry;exact Billck|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
      cbn [OPTION_MAP result_view]. f_equal. f_equal.
      replace k with ((k - 1) + 1) at 2 by lia. rewrite find_lab_cons_S. reflexivity.
    + exists ck, t2. split; [apply loop_entry;exact Billck|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
    + exists ck, t2. split; [apply loop_entry;exact Billck|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
    + exists ck, t2. split; [apply loop_entry;exact Billck|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
    + exfalso; exact (Hr eq_refl).
Qed.



End FlattenCorrect.
