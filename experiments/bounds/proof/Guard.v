From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Body.
Open Scope N_scope.
Section Loop.
Context {F : Type}.
Definition guard k e :=
 forall (s : state 64 F) i n, pos s i n -> i <= n -> n + 32 < 2^64 ->
 exists w, eval s e = Some (Val (Word w)) /\
 (negb (bool_decide (w = n2w 0)) = true -> i+k <= n).
Lemma guard_chunk k : k <= 32 -> guard k (chunk k).
Proof.
 intros L s i n P H B. unfold chunk.
 change (exists w : word 64, match eval s (Var Local lim), eval s (inc k) with
    | Some (Val (Word x)),Some (Val (Word y)) =>
      Some (@ValWord 64 (if word_cmp NotLower x y then n2w 1 else n2w 0))
    | _,_ => None end = Some (Val (Word w)) /\ (negb (bool_decide (w = n2w 0)) = true -> i+k <= n)).
 rewrite (eval_inc _ _ _ k P). cbn [eval word_cmp]; rewrite (proj2 P).
 cbn [ValWord]. rewrite word_lo_w2n,!w2n_n2w.
 change (dimword 64) with (2^64). rewrite !N.mod_small by lia.
 destruct (n <? i+k) eqn:E.
 - exists (n2w 0); split; [reflexivity|discriminate].
 - exists (n2w 1); split; [reflexivity|]. intro; apply N.ltb_ge; exact E.
Qed.
Lemma guard_remains : guard 1 remains.
Proof.
 intros s i n P H B. unfold remains. cbn [eval]; rewrite (proj1 P),(proj2 P).
 cbn [ValWord word_cmp]; rewrite word_lo_w2n,!w2n_n2w.
 change (dimword 64) with (2^64). rewrite !N.mod_small by lia.
 destruct (i <? n) eqn:E.
 - exists (n2w 1); split; [reflexivity|]. apply N.ltb_lt in E; lia.
 - exists (n2w 0); split; [reflexivity|discriminate].
Qed.
Definition account i n (s : state 64 F) r (u : state 64 F) :=
 clock s+i <= clock u+n /\
 (r = @None (result 64) -> exists j, pos u j n /\ j <= n /\ clock s+i <= clock u+j).
Definition phase (p : prog 64) :=
 forall s i n r u, pos s i n -> i <= n -> n+32 < 2^64 ->
 evaluate (p,s) = (r,u) -> account i n s r u.
Lemma unchanged s i n : pos s i n -> i <= n -> account i n s None s.
Proof. intros P L; split; [lia|]. intro; exists i; split; [assumption|split;lia]. Qed.
Lemma phase_seq p q : phase p -> phase q -> phase (Seq p q).
Proof.
 intros A B s i n r u P L Z E. rewrite evaluate_unfold in E; cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E; destruct (evaluate (p,s)) as [t v] eqn:G.
 specialize (A _ _ _ _ _ P L Z G).
 destruct t; [injection E as R U; subst;exact A|].
 destruct (proj2 A eq_refl) as (j&J&M&C).
 destruct (B _ _ _ _ _ J M Z E) as [D K]. split; [lia|].
 intro W; destruct (K W) as (l&H1&H2&H3); exists l; split; [exact H1|split; lia].
Qed.
Lemma phase_loop k e p : 0 < k -> guard k e -> storeStep (F:=F) k p -> phase (While e p).
Proof.
 intros L G B.
 assert (X : forall m s i n r u, clock s = m -> pos s i n -> i <= n -> n+32 < 2^64 ->
   evaluate (While e p,s) = (r,u) -> account i n s r u).
 { induction m as [m IH] using (well_founded_induction N.lt_wf_0).
   intros s i n r u M P A Z E.
   destruct (G _ _ _ P A Z) as (w&D&T).
   rewrite evaluate_unfold in E; cbn [evaluate_body] in E; rewrite D in E.
   destruct (negb _) eqn:K; [|injection E as R U;subst;apply unchanged;auto].
   specialize (T eq_refl).
   destruct (clock s =? 0) eqn:V.
   - injection E as R U; subst; split; [cbn [clock empty_locals set_locals];lia|discriminate].
   - apply N.eqb_neq in V. rewrite fix_clock_evaluate in E.
     destruct (evaluate (p,dec_clock s)) as [t v] eqn:W.
     destruct (B (dec_clock s) i n t v P W) as (C&NC&NB&J).
     cbn [clock set_clock dec_clock] in C.
     destruct t as [a|].
     + destruct a; try contradiction; injection E as R U; subst; split; try lia; discriminate.
     + destruct (IH (clock v) ltac:(lia) v (i+k) n r u eq_refl (J eq_refl) T Z E) as [X Y].
       split; [lia|]. intro H; destruct (Y H) as (j&Q&R&S).
       exists j. split; [assumption|]. split; lia. }
 intros s i n r u. exact (X _ s i n r u eq_refl).
Qed.
End Loop.
