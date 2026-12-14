From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.num.extra_theories Require Import bit.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.HOL.src.finite_maps Require sptree.
From Galette.HOL.examples.machine_code.hoare_triple Require Import set_sep.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require Import backend_common stackLang.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.semantics Require wordSem.
From Galette.cakeml.compiler.backend.semantics Require Import stackSem stackProps.
From Galette.cakeml.compiler.backend Require stack_remove.
From Galette.cakeml.semantics Require ast.
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.

From Candidate Require Import RemovedBase.
From Candidate Require Import Removed.
From Candidate Require RawBar.

Definition active (n : N) := negb (n =? 4) && negb (n =? 6).
Definition direct (d : N + N) :=
 match d with inl n => active n | inr _ => false end.
Fixpoint regular {a} (p:prog a) :=
 match p with
 | Seq x y | If _ _ _ x y => regular x && regular y
 | Loop x => regular x
 | JumpLower _ _ n | RawCall n => active n
 | Call ret d handler =>
    direct d && (match ret with Some (x,_) => regular x | None => true end) &&
       (match handler with Some (x,_) => regular x | None => true end)
 | StoreConsts _ _ _ | Install _ _ _ _ _ => false
 | _ => true
 end.
Section Static.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s t:state a c ffi_t).
Definition Clean s :=
 (forall n p, lookup n (code s) = SOME p -> active n = true -> regular p = true) /\
 (forall n, FST (SND (compile_oracle s n)) = []).
Lemma next_clean p s r t : evaluate (p,s) = (r,t) -> Clean s -> Clean t.
Proof.
 intros E (A&B).
 destruct (evaluate_code_bitmaps p s r t E) as (k&J&L&_).
 split.
 - intros n q D R. rewrite L in D.
   apply RawBar.lookup_FOLDL_union_IMP in D as [D|(m&F&D)];[eapply A;eauto|].
   apply in_map_iff in F as (x&<-&F).
   apply In_GENLIST_iff in F as (i&Z&->).
   change (lookup n (fromAList (FST (SND (compile_oracle s i)))) = SOME q) in D.
   rewrite B in D. discriminate.
 - intros n. rewrite J. unfold shift_seq. apply B.
Qed.
Lemma target_clean s d regs0 p : Clean s -> direct d = true ->
 find_code d (regs0 : fmap N (word_loc a)) (code s) = SOME p -> regular p = true.
Proof.
 intros (A&B) H D. destruct d as [n|i]; [eapply A; eauto|discriminate].
Qed.
End Static.
Section RecCases.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.
Variables (jump : bool) (off : word a * word a) (k : N).

Definition IHT (x : prog a * state a c ffi_t) : Prop :=
  forall y, eval_lt y x -> forall r s2 t1, evaluate y = (r, s2) -> r <> SOME Error ->
    state_rel jump off k (snd y) t1 -> reg_bound (fst y) k = true -> regular (fst y) = true -> Clean (snd y) -> cc_concl jump off k (fst y) r s2 t1.

Lemma add_clock_none (p : prog a) (X Y : state a c ffi_t) ck ck' :
  evaluate (p, set_clock (ck + clock X) X) = (NONE, Y) ->
  evaluate (p, set_clock (ck + ck' + clock X) X) = (NONE, set_clock (clock Y + ck') Y).
Proof.
  intros E. assert (Hn : (@NONE (result a)) <> SOME TimeOut) by discriminate.
  pose proof (evaluate_add_clock ck' _ _ _ _ (conj E Hn)) as E'.
  rewrite clock_set_clock, set_clock_set_clock in E'. rewrite <- E'. f_equal. f_equal. f_equal. lia.
Qed.

Lemma add_clock_some (p : prog a) (X Y : state a c ffi_t) ck ck' res :
  evaluate (p, set_clock (ck + clock X) X) = (res, Y) -> res <> SOME TimeOut ->
  evaluate (p, set_clock (ck + ck' + clock X) X) = (res, set_clock (clock Y + ck') Y).
Proof.
  intros E Hn.
  pose proof (evaluate_add_clock ck' _ _ _ _ (conj E Hn)) as E'.
  rewrite clock_set_clock, set_clock_set_clock in E'. rewrite <- E'. f_equal. f_equal. f_equal. lia.
Qed.

Lemma cc_seq p1 p2 s1 r s2 t1 (IH : IHT (Seq p1 p2, s1)) :
  evaluate (Seq p1 p2, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (Seq p1 p2) k = true -> regular (Seq p1 p2) = true -> Clean s1 -> cc_concl jump off k (Seq p1 p2) r s2 t1.
Proof.
  intros He Hr H Hb Valid CS. cbn [regular] in Valid. apply andb_true_iff in Valid as [Ok1 Ok2]. cbn [reg_bound] in Hb. apply andb_true_iff in Hb as [Hb1 Hb2].
  rewrite ev_seq in He. destruct (evaluate (p1, s1)) as [res s'] eqn:E1.
  assert (Hres : res <> SOME Error) by (destruct res; [injection He as -> _; exact Hr|discriminate]).
  assert (Hlt1 : eval_lt (p1, s1) (Seq p1 p2, s1)) by (right; cbn [fst snd psize]; split; [reflexivity|lia]).
  destruct (IH (p1, s1) Hlt1 res s' t1 E1 Hres H Hb1 Ok1 CS) as (ck & Tax & t2 & E2 & P2). cbn [fst] in E2.
  destruct res as [x|].
  - injection He as <- <-. exists ck; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t2. split; [cbn [stack_remove.comp]; apply ev_seq_some; exact E2|exact P2].
  - cbn [cc_post] in P2. pose proof (evaluate_clock _ _ _ _ E1) as Hc.
    assert (Hlt2 : eval_lt (p2, s') (Seq p1 p2, s1)).
    { destruct (N.eq_dec (clock s') (clock s1)) as [Ec|Ec]; [right; cbn [fst snd psize]; split; [exact Ec|lia]|left; cbn [snd]; lia]. }
    destruct (IH (p2, s') Hlt2 r s2 t2 He Hr P2 Hb2 Ok2 (next_clean _ _ _ _ E1 CS)) as (ck' & Tax2 & t3 & E3 & P3).
    exists (ck + ck'); split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t3. split; [|exact P3]. cbn [stack_remove.comp].
    rewrite (ev_seq_none _ _ _ _ (add_clock_none _ _ _ ck ck' E2)). rewrite N.add_comm. exact E3.
Qed.

Lemma cc_if cmp0 rg ri p1 p2 s1 r s2 t1 (IH : IHT (If cmp0 rg ri p1 p2, s1)) :
  evaluate (If cmp0 rg ri p1 p2, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (If cmp0 rg ri p1 p2) k = true -> regular (If cmp0 rg ri p1 p2) = true -> Clean s1 -> cc_concl jump off k (If cmp0 rg ri p1 p2) r s2 t1.
Proof.
  intros He Hr H Hb Valid CS. cbn [regular] in Valid. apply andb_true_iff in Valid as [Ok1 Ok2]. cbn [reg_bound] in Hb.
  apply andb_true_iff in Hb as [Hb Hb2]. apply andb_true_iff in Hb as [Hb Hb1].
  apply andb_true_iff in Hb as [Hrg Hri]. apply N.ltb_lt in Hrg.
  assert (Gi : forall C, get_var_imm ri (set_clock C t1) = get_var_imm ri s1).
  { intros C. destruct ri as [n|w]; cbn [get_var_imm]; [|reflexivity].
    rewrite get_var_set_clock. apply N.ltb_lt in Hri. exact (sr_get_var _ _ _ _ _ _ H Hri). }
  assert (Gr : forall C, get_var rg (set_clock C t1) = get_var rg s1)
    by (intros C; rewrite get_var_set_clock; exact (sr_get_var _ _ _ _ _ _ H Hrg)).
  rewrite ev_if in He.
  destruct (get_var rg s1) as [x|] eqn:Ex; [|injection He as <- <-; congruence].
  destruct (get_var_imm ri s1) as [y|] eqn:Ey; [|injection He as <- <-; congruence].
  destruct (wordSem.word_cmp cmp0 x y) as [[|]|] eqn:Ec; [| |injection He as <- <-; congruence].
  - assert (Hlt : eval_lt (p1, s1) (If cmp0 rg ri p1 p2, s1)) by (right; cbn [fst snd psize]; split; [reflexivity|lia]).
    destruct (IH (p1, s1) Hlt r s2 t1 He Hr H Hb1 Ok1 CS) as (ck & Tax & t2 & E2 & P2). exists ck; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t2. split; [|exact P2].
    cbn [stack_remove.comp]. rewrite ev_if, Gr, Gi, Ec. exact E2.
  - assert (Hlt : eval_lt (p2, s1) (If cmp0 rg ri p1 p2, s1)) by (right; cbn [fst snd psize]; split; [reflexivity|lia]).
    destruct (IH (p2, s1) Hlt r s2 t1 He Hr H Hb2 Ok2 CS) as (ck & Tax & t2 & E2 & P2). exists ck; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t2. split; [|exact P2].
    cbn [stack_remove.comp]. rewrite ev_if, Gr, Gi, Ec. exact E2.
Qed.

Lemma cc_post_exit_loop res s' t2 :
  cont_loop res = false -> res <> SOME Error -> cc_post jump off k res s' t2 -> cc_post jump off k (exit_loop res) s' t2.
Proof.
  intros Hc Hn P. destruct res as [[x|x|n|n|w| |f|]|]; cbn [exit_loop cont_loop cc_post] in *; try exact P;
    try discriminate Hc; destruct (n =? 0); exact P.
Qed.

Lemma dec_clock_add (X : state a c ffi_t) ck : clock X <> 0 ->
  dec_clock (set_clock (ck + clock X) X) = set_clock (ck + clock (dec_clock X)) (dec_clock X).
Proof. intros H. unfold dec_clock. rewrite !clock_set_clock, !set_clock_set_clock. f_equal. lia. Qed.

Lemma dec_clock_add2 (X : state a c ffi_t) ck : clock X <> 0 ->
  dec_clock (set_clock (clock X + ck) X) = set_clock (ck + clock (dec_clock X)) (dec_clock X).
Proof. intros H. unfold dec_clock. rewrite !clock_set_clock, !set_clock_set_clock. f_equal. lia. Qed.

Lemma cc_loop p1 s1 r s2 t1 (IH : IHT (Loop p1, s1)) :
  evaluate (Loop p1, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (Loop p1) k = true -> regular (Loop p1) = true -> Clean s1 -> cc_concl jump off k (Loop p1) r s2 t1.
Proof.
  intros He Hr H Hb Valid CS. cbn [regular] in Valid.  cbn [reg_bound] in Hb.
  rewrite ev_loop in He. destruct (evaluate (p1, s1)) as [res s'] eqn:E1.
  assert (Hres : res <> SOME Error)
    by (intros ->; cbn [cont_loop exit_loop] in He; injection He as <- _; congruence).
  assert (Hlt1 : eval_lt (p1, s1) (Loop p1, s1)) by (right; cbn [fst snd psize]; split; [reflexivity|lia]).
  destruct (IH (p1, s1) Hlt1 res s' t1 E1 Hres H Hb Valid CS) as (ck & Tax & t2 & E2 & P2). cbn [fst] in E2.
  destruct (cont_loop res) eqn:Ecl.
  - assert (Rel : state_rel jump off k s' t2)
      by (destruct res as [[]|]; cbn [cont_loop] in Ecl; try discriminate Ecl; exact P2).
    pose proof (sr_clock _ _ _ _ _ Rel) as Hct.
    assert (Hnt : res <> SOME TimeOut) by (intros ->; discriminate Ecl).
    destruct (clock s' =? 0) eqn:Ez.
    + injection He as <- <-. exists ck; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists (empty_env t2). split.
      * cbn [stack_remove.comp]. rewrite ev_loop, E2, Ecl, Hct, Ez. reflexivity.
      * exact (sr_ffi _ _ _ _ _ Rel).
    + apply N.eqb_neq in Ez. unfold STOP in He. pose proof (evaluate_clock _ _ _ _ E1) as Hc.
      assert (Hlt2 : eval_lt (Loop p1, dec_clock s') (Loop p1, s1))
        by (left; cbn [snd]; unfold dec_clock; rewrite clock_set_clock; lia).
      destruct (IH (Loop p1, dec_clock s') Hlt2 r s2 (dec_clock t2) He Hr (state_rel_dec_clock _ _ _ _ _ Rel) Hb Valid (next_clean _ _ _ _ E1 CS))
        as (ck' & Tax2 & t3 & E3 & P3).
      exists (ck + ck'); split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t3. split; [|exact P3]. cbn [stack_remove.comp] in E3 |- *.
      rewrite ev_loop, (add_clock_some _ _ _ ck ck' _ E2 Hnt), Ecl, clock_set_clock.
      replace (clock t2 + ck' =? 0) with false by (symmetry; apply N.eqb_neq; lia).
      unfold STOP. rewrite dec_clock_add2 by lia. exact E3.
  - injection He as <- <-. exists ck; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t2. split.
    + cbn [stack_remove.comp]. rewrite ev_loop, E2, Ecl. reflexivity.
    + apply cc_post_exit_loop; assumption.
Qed.

Lemma cc_post_bad_fun res s' t2 :
  bad_fun_return res = false -> cc_post jump off k res s' t2 -> cc_post jump off k res s' t2.
Proof. intros _ P; exact P. Qed.

Lemma cc_jumplower r1 r2 dest s1 r s2 t1 (IH : IHT (JumpLower r1 r2 dest, s1)) :
  evaluate (JumpLower r1 r2 dest, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (JumpLower r1 r2 dest : prog a) k = true -> regular (@JumpLower a r1 r2 dest) = true -> Clean s1 -> cc_concl jump off k (JumpLower r1 r2 dest) r s2 t1.
Proof.
  intros He Hr H Hb Valid CS. cbn [regular] in Valid.  cbn [reg_bound] in Hb. apply andb_true_iff in Hb as [Hb1 Hb2]. apply N.ltb_lt in Hb1, Hb2.
  rewrite ev_jumplower in He.
  rewrite <- (sr_get_var _ _ _ _ _ _ H Hb1), <- (sr_get_var _ _ _ _ _ _ H Hb2) in He.
  destruct (get_var r1 t1) as [[x|]|] eqn:E1; cbv beta iota in He; try (injection He as <- <-; congruence).
  destruct (get_var r2 t1) as [[y|]|] eqn:E2; cbv beta iota in He; try (injection He as <- <-; congruence).
  destruct (word_cmp Lower x y) eqn:Ecmp.
  - destruct (find_code (inl dest) (regs s1) (code s1)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
    destruct (find_code_lemma jump off k s1 t1 (inl dest) prog0 (conj H (conj Logic.I Ef)))
      as [Ef' Hbp].
    pose proof (sr_clock _ _ _ _ _ H) as Hct.
    destruct (clock s1 =? 0) eqn:Ez.
    + injection He as <- <-. apply (cc_zero _ _ _ _ _ _ _ (empty_env t1)).
      * cbn [stack_remove.comp]. rewrite ev_jumplower, E1, E2. cbv beta iota. rewrite Ecmp, Ef', Hct, Ez. reflexivity.
      * exact (sr_ffi _ _ _ _ _ H).
    + apply N.eqb_neq in Ez.
      destruct (evaluate (prog0, dec_clock s1)) as [res s'] eqn:Ev.
      destruct (bad_fun_return res) eqn:Ebad; injection He as <- <-; [congruence|].
      assert (Hlt : eval_lt (prog0, dec_clock s1) (JumpLower r1 r2 dest, s1))
        by (left; cbn [snd]; unfold dec_clock; rewrite clock_set_clock; lia).
      destruct (IH (prog0, dec_clock s1) Hlt res s' (dec_clock t1) Ev Hr (state_rel_dec_clock _ _ _ _ _ H) Hbp (proj1 CS _ _ Ef Valid) CS)
        as (ck & Tax & t2 & E3 & P3). cbn [fst] in E3.
      exists ck; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t2. split; [|exact P3]. cbn [stack_remove.comp].
      rewrite ev_jumplower. rewrite !get_var_set_clock, E1, E2. cbv beta iota. rewrite Ecmp.
      rewrite regs_set_clock, code_set_clock, Ef', clock_set_clock.
      replace (ck + clock t1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
      rewrite dec_clock_add by lia. rewrite E3, Ebad. reflexivity.
  - injection He as <- <-. apply (cc_zero _ _ _ _ _ _ _ t1); [|exact H].
    cbn [stack_remove.comp]. rewrite ev_jumplower, E1, E2. cbv beta iota. rewrite Ecmp. reflexivity.
Qed.

End RecCases.

Section RecCases2.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.
Variables (jump : bool) (off : word a * word a) (k : N).

Lemma ev_rawcall_eq dest (X : state a c ffi_t) :
  evaluate (RawCall dest, X) =
  match lookup dest (code X) with
  | NONE => (SOME Error, X)
  | SOME prog0 =>
      match dest_Seq prog0 with
      | SOME (_, body) =>
          if (clock X =? 0) then (SOME TimeOut, empty_env X) else
            match evaluate (body, dec_clock X) with
            | (res, s) => if bad_fun_return res then (SOME Error, s) else (res, s)
            end
      | _ => (SOME Error, X)
      end
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma cc_rawcall dest s1 r s2 t1 (IH : IHT jump off k (RawCall dest, s1)) :
  evaluate (RawCall dest, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  active dest = true -> Clean s1 -> cc_concl jump off k (RawCall dest) r s2 t1.
Proof.
  intros He Hr H Valid CS. rewrite ev_rawcall_eq in He.
  destruct (lookup dest (code s1)) as [prog0|] eqn:El; [|injection He as <- <-; congruence].
  destruct (proj1 (sr_code_rel _ _ _ _ _ H) _ _ El) as [Hbp El'].
  destruct (dest_Seq prog0) as [[x body]|] eqn:Eds; [|injection He as <- <-; congruence].
  assert (Ep : prog0 = Seq x body) by (destruct prog0; try discriminate Eds; injection Eds as -> ->; reflexivity).
  subst prog0.
  pose proof (proj1 CS _ _ El Valid) as BodyOk.
  cbn [regular] in BodyOk. apply andb_true_iff in BodyOk as [_ BO].
  cbn [reg_bound] in Hbp. apply andb_true_iff in Hbp as [_ Hbb].
  pose proof (sr_clock _ _ _ _ _ H) as Hct.
  destruct (clock s1 =? 0) eqn:Ez.
  - injection He as <- <-. apply (cc_zero _ _ _ _ _ _ _ (empty_env t1)).
    + cbn [stack_remove.comp]. rewrite ev_rawcall_eq, El'. cbn [stack_remove.comp dest_Seq]. rewrite Hct, Ez. reflexivity.
    + exact (sr_ffi _ _ _ _ _ H).
  - apply N.eqb_neq in Ez.
    destruct (evaluate (body, dec_clock s1)) as [res s'] eqn:Ev.
    destruct (bad_fun_return res) eqn:Ebad; injection He as <- <-; [congruence|].
    assert (Hlt : eval_lt (body, dec_clock s1) (RawCall dest, s1))
      by (left; cbn [snd]; unfold dec_clock; rewrite clock_set_clock; lia).
    destruct (IH (body, dec_clock s1) Hlt res s' (dec_clock t1) Ev Hr (state_rel_dec_clock _ _ _ _ _ H) Hbb BO CS)
      as (ck & Tax & t2 & E3 & P3). cbn [fst] in E3.
    exists ck; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t2. split; [|exact P3]. cbn [stack_remove.comp].
    rewrite ev_rawcall_eq, code_set_clock, El'. cbn [stack_remove.comp dest_Seq]. rewrite clock_set_clock.
    replace (ck + clock t1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
    rewrite dec_clock_add by lia. rewrite E3, Ebad. reflexivity.
Qed.

Definition ev_call_eq := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (@evaluate_def a c ffi_t))))))))))))))))))).

Lemma call_state (t1 : state a c ffi_t) lr v ck0 :
  clock t1 <> 0 ->
  dec_clock (set_var lr v (set_clock (ck0 + clock t1) t1)) =
  set_clock (ck0 + clock (dec_clock (set_var lr v t1))) (dec_clock (set_var lr v t1)).
Proof. intros H. rewrite set_var_set_clock. change (clock t1) with (clock (set_var lr v t1)) at 1. apply dec_clock_add. exact H. Qed.

Ltac call_prefix Ef' :=
  cbn [stack_remove.comp]; rewrite ev_call_eq; cbv beta iota;
  rewrite regs_set_clock, code_set_clock, Ef'; cbv beta iota;
  rewrite clock_set_clock.

Lemma cc_call ret dest h s1 r s2 t1 (IH : IHT jump off k (Call ret dest h, s1)) :
  evaluate (Call ret dest h, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (Call ret dest h) k = true -> regular (Call ret dest h) = true -> Clean s1 -> cc_concl jump off k (Call ret dest h) r s2 t1.
Proof.
  intros He Hr H Hb Valid CS. cbn [regular] in Valid. apply andb_true_iff in Valid as [V1 VH]. apply andb_true_iff in V1 as [Vd VR]. cbn [reg_bound] in Hb. apply andb_true_iff in Hb as [Hd Hrb].
  assert (Hdest : match dest with inl _ => True | inr i => i < k end)
    by (destruct dest; [exact Logic.I|apply N.ltb_lt; exact Hd]).
  rewrite ev_call_eq in He. pose proof (sr_clock _ _ _ _ _ H) as Hct.
  destruct ret as [[rh [lr [l1 l2]]]|].
  2: {
    destruct (find_code dest (regs s1) (code s1)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
    destruct (find_code_lemma jump off k s1 t1 dest prog0 (conj H (conj Hdest Ef)))
      as [Ef' Hbp].
    destruct (negb (bool_decide (h = NONE))) eqn:Eh; [injection He as <- <-; congruence|].
    destruct (clock s1 =? 0) eqn:Ez.
    - injection He as <- <-. apply (cc_zero _ _ _ _ _ _ _ (empty_env t1)).
      + cbn [stack_remove.comp]. rewrite ev_call_eq. cbv beta iota. rewrite Ef'.
        destruct h as [[hh [k1 k2]]|]; [|]; cbn [stack_remove.comp] in *.
        all: rewrite ?Eh; cbv beta iota; rewrite ?Hct, ?Ez; try reflexivity.
        all: exfalso; apply negb_false_iff, bool_decide_spec in Eh; discriminate Eh.
      + exact (sr_ffi _ _ _ _ _ H).
    - apply N.eqb_neq in Ez.
      destruct (evaluate (prog0, dec_clock s1)) as [res s'] eqn:Ev.
      destruct (bad_fun_return res) eqn:Ebad; injection He as <- <-; [congruence|].
      assert (Hlt : eval_lt (prog0, dec_clock s1) (Call NONE dest h, s1))
        by (left; cbn [snd]; unfold dec_clock; rewrite clock_set_clock; lia).
      destruct (IH (prog0, dec_clock s1) Hlt res s' (dec_clock t1) Ev Hr (state_rel_dec_clock _ _ _ _ _ H) Hbp (target_clean _ _ _ _ CS Vd Ef) CS)
        as (ck & Tax & t2 & E3 & P3). cbn [fst] in E3.
      exists ck; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t2. split; [|exact P3].
      apply negb_false_iff, bool_decide_spec in Eh. subst h.
      cbn [stack_remove.comp]. rewrite ev_call_eq. cbv beta iota.
      rewrite regs_set_clock, code_set_clock, Ef'. cbv beta iota.
      rewrite (proj2 (negb_false_iff _) (proj2 (bool_decide_spec _) eq_refl)).
      rewrite clock_set_clock.
      replace (ck + clock t1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
      rewrite dec_clock_add by lia. rewrite E3, Ebad. reflexivity. }
  apply andb_true_iff in Hrb as [Hrb Hhb]. apply andb_true_iff in Hrb as [Hrh Hlr]. apply N.ltb_lt in Hlr.
  destruct (find_code dest (regs s1 \\ lr) (code s1)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
  destruct (find_code_lemma2 jump off k s1 t1 dest prog0 lr (conj H (conj Hdest Ef)))
    as [Ef' Hbp].
  destruct (clock s1 =? 0) eqn:Ez.
  { injection He as <- <-. apply (cc_zero _ _ _ _ _ _ _ (empty_env t1)).
    - cbn [stack_remove.comp]. rewrite ev_call_eq. cbv beta iota. rewrite Ef'. cbv beta iota. rewrite Hct, Ez. reflexivity.
    - exact (sr_ffi _ _ _ _ _ H). }
  apply N.eqb_neq in Ez.
  set (Ys := dec_clock (set_var lr (Loc l1 l2) s1)) in He |- *.
  set (Yt := dec_clock (set_var lr (Loc l1 l2) t1)).
  assert (HY : state_rel jump off k Ys Yt)
    by (apply state_rel_dec_clock, state_rel_set_var; split; [exact H|exact Hlr]).
  destruct (evaluate (prog0, Ys)) as [res s'] eqn:Ev.
  assert (Hres : res <> SOME Error) by (intros ->; cbv beta iota in He; injection He as <- _; congruence).
  assert (HcY : clock Ys < clock s1) by (subst Ys; unfold dec_clock; rewrite clock_set_clock; cbn [clock set_var set_regs]; lia).
  assert (Hlt : eval_lt (prog0, Ys) (Call (SOME (rh, (lr, (l1, l2)))) dest h, s1)) by (left; exact HcY).
  destruct (IH (prog0, Ys) Hlt res s' Yt Ev Hres HY Hbp (target_clean _ _ _ _ CS Vd Ef) CS) as (ck & Tax & t2 & E2 & P2). cbn [fst] in E2.
  pose proof (evaluate_clock _ _ _ _ Ev) as Hcs'.
  assert (Pre : forall ck0, dec_clock (set_var lr (Loc l1 l2) (set_clock (ck0 + clock t1) t1)) =
                            set_clock (ck0 + clock Yt) Yt) by (intros ck0; subst Yt; apply call_state; lia).
  destruct res as [[x|x|n|n|w| |f|]|]; cbv beta iota in He.
  - (* Result *)
    destruct (bool_decide (x = Loc l1 l2)) eqn:Ex; cbn [negb] in He; [|injection He as <- <-; congruence].
    cbn [cc_post] in P2.
    assert (Hlt2 : eval_lt (rh, s') (Call (SOME (rh, (lr, (l1, l2)))) dest h, s1)) by (left; cbn [snd]; lia).
    destruct (IH (rh, s') Hlt2 r s2 t2 He Hr P2 Hrh VR (next_clean _ _ _ _ Ev CS)) as (ck' & Tax2 & t3 & E3 & P3).
    exists (ck + ck'); split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t3. split; [|exact P3].
    call_prefix Ef'. replace (ck + ck' + clock t1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
    rewrite Pre, (add_clock_some _ _ _ ck ck' _ E2 ltac:(discriminate)). cbv beta iota.
    rewrite Ex. cbn [negb]. rewrite N.add_comm. exact E3.
  - (* Exception *)
    destruct h as [[hh [k1 k2]]|].
    + destruct (bool_decide (x = Loc k1 k2)) eqn:Ex; cbn [negb] in He; [|injection He as <- <-; congruence].
      cbn [cc_post] in P2. cbn [reg_bound] in Hhb.
      assert (Hlt2 : eval_lt (hh, s') (Call (SOME (rh, (lr, (l1, l2)))) dest (SOME (hh, (k1, k2))), s1))
        by (left; cbn [snd]; lia).
      destruct (IH (hh, s') Hlt2 r s2 t2 He Hr P2 Hhb VH (next_clean _ _ _ _ Ev CS)) as (ck' & Tax2 & t3 & E3 & P3).
      exists (ck + ck'); split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t3. split; [|exact P3].
      call_prefix Ef'. replace (ck + ck' + clock t1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
      rewrite Pre, (add_clock_some _ _ _ ck ck' _ E2 ltac:(discriminate)). cbv beta iota.
      rewrite Ex. cbn [negb]. rewrite N.add_comm. exact E3.
    + injection He as <- <-. exists ck; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t2. split; [|exact P2].
      call_prefix Ef'. replace (ck + clock t1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
      rewrite Pre, E2. reflexivity.
  - injection He as <- <-; congruence.
  - injection He as <- <-; congruence.
  - injection He as <- <-. exists ck; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t2. split; [|exact P2].
    call_prefix Ef'. replace (ck + clock t1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
    rewrite Pre, E2. reflexivity.
  - injection He as <- <-. exists ck; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t2. split; [|exact P2].
    call_prefix Ef'. replace (ck + clock t1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
    rewrite Pre, E2. reflexivity.
  - injection He as <- <-. exists ck; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t2. split; [|exact P2].
    call_prefix Ef'. replace (ck + clock t1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
    rewrite Pre, E2. reflexivity.
  - congruence.
  - injection He as <- <-; congruence.
Qed.

End RecCases2.

Section Main.
Context {a : N} {c ffi_t : Type}.

Lemma comp_correct_gen jump off k : forall (x : prog a * state a c ffi_t) r s2 t1,
  evaluate x = (r, s2) -> r <> SOME Error -> state_rel jump off k (snd x) t1 ->
  reg_bound (fst x) k = true -> regular (fst x) = true -> Clean (snd x) -> cc_concl jump off k (fst x) r s2 t1.
Proof.
  intros x; induction x as [[p s] IH] using (well_founded_induction eval_lt_wf).
  intros r s2 t1 He Hr H Hb Valid CS; cbn [fst snd] in *.
  assert (IH' : IHT jump off k (p, s)) by exact IH. clear IH.
  destruct p.
  - eapply cc_skip; eassumption.
  - eapply cc_inst; eassumption.
  - eapply cc_get; eassumption.
  - eapply cc_set; eassumption.
  - eapply cc_opcurrheap; eassumption.
  - eapply cc_call; eassumption.
  - eapply cc_seq; eassumption.
  - eapply cc_if; eassumption.
  - eapply cc_loop; eassumption.
  - eapply cc_jumplower; eassumption.
  - eapply cc_alloc; eassumption.
  - discriminate Valid.
  - eapply cc_raise; eassumption.
  - eapply cc_return; eassumption.
  - eapply cc_break; eassumption.
  - eapply cc_continue; eassumption.
  - eapply cc_ffi; eassumption.
  - eapply cc_tick; eassumption.
  - eapply cc_locvalue; eassumption.
  - discriminate Valid.
  - destruct a0. eapply cc_shmemop; eassumption.
  - eapply cc_cbw; eassumption.
  - eapply cc_dbw; eassumption.
  - eapply cc_rawcall; eassumption.
  - eapply cc_stackalloc; eassumption.
  - eapply cc_stackfree; eassumption.
  - eapply cc_stackstore; eassumption.
  - eapply cc_stackstoreany; eassumption.
  - eapply cc_stackload; eassumption.
  - eapply cc_stackloadany; eassumption.
  - eapply cc_stackgetsize; eassumption.
  - eapply cc_stacksetsize; eassumption.
  - eapply cc_bitmapload; eassumption.
  - eapply cc_halt; eassumption.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "comp_correct" *)

Theorem remove_entry off k (s t:state a c ffi_t) n r u :
  state_rel false off k s t -> Clean s ->
  evaluate (Call NONE (inl 64) NONE,set_clock n s) = (r,u) -> r <> SOME Error ->
  exists v, evaluate (Call NONE (inl 64) NONE,set_clock n t) = (r,v) /\ ffi v = ffi u.
Proof.
 intros R A E H.
 pose proof (state_rel_with_clock false off k s t n R) as C.
 destruct (comp_correct_gen _ _ _ (_,_) _ _ _ E H C eq_refl eq_refl A) as (ck&Z&v&B&D).
 rewrite (Z eq_refl), N.add_0_l, set_clock_same in B.
 exists v. split; [exact B|]. destruct r as [[]|];try exact D;exact (sr_ffi _ _ _ _ _ D).
Qed.
End Main.
