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
From InitE.Guest Require Import Ast.
From Candidate Require Import Guard.
From Candidate Require Import Source Guest CertificateTable Events.
Open Scope hol_string_scope.
From Candidate Require Import Witness Scalar Counter Frame Caps.
From Candidate Require Import Loops Recursion.
From Candidate Require Import Progress.
From Galette.HOL.src.integer Require Import integer_word.
Open Scope N_scope.
Section Steps.
Context {F : Type}.
Lemma pushed x y (s t : state 64 F) v i n :
 y <> ix -> y <> x -> pair x s i n ->
 pair x (set_var y v (set_locals (locals s) t)) i n.
Proof.
 intros A B H. unfold pair. cbn [set_var set_locals locals].
 rewrite !FLOOKUP_UPDATE. destruct (decide (y=ix)),(decide (y=x));auto;congruence.
Qed.
Lemma pop x y (s t : state 64 F) i n :
 y <> ix -> y <> x -> pair x t i n ->
 pair x (set_locals (res_var (locals t) (y,FLOOKUP (locals s) y)) t) i n.
Proof.
 intros A B H. unfold pair. cbn [set_locals locals]. rewrite !FLOOKUP_pan_res_var_thm.
 destruct (decide (ix=y)), (decide (x=y));auto;congruence.
Qed.
Lemma prog_dec x k y sh e p : y <> ix -> y <> x ->
 @progress F x k p -> @progress F x k (Dec y sh e p).
Proof.
 intros A B G s i n r u P E K. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|];[|injection E as R U;subst;contradiction].
 destruct (bool_decide _); [|injection E as R U;subst;contradiction].
 destruct (evaluate (p,_)) as [z m] eqn:W. injection E as R U;subst r u.
 destruct (G _ _ _ _ _ (pushed x y s s v i n A B P) W K) as [H D].
 split;[exact H|]. apply pop; assumption.
Qed.
Lemma prog_deccall x k y sh f xs p : y <> ix -> y <> x ->
 @progress F x k p -> @progress F x k (DecCall y sh f xs p).
Proof.
 intros A B G s i n r u P E K. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 match type of E with context[match ?opt with _ => _ end] => destruct opt as [vs|] end;
 [|injection E as R U;subst;contradiction].
 destruct (lookup_code _ _ _) as [[q [lc ret]]|]; [|injection E as R U;subst;contradiction].
 destruct (clock s =? 0); [injection E as R U;subst;contradiction|].
 rewrite fix_clock_evaluate in E. destruct (evaluate (q,_)) as [[v|] t]; [destruct v|];
 try (injection E as R U;subst;contradiction).
 destruct (_ && _)%bool; [|injection E as R U;subst;contradiction].
 destruct (evaluate (p,_)) as [z m] eqn:W. injection E as R U;subst r u.
 match type of W with evaluate (p,set_var y ?a _) = _ =>
   destruct (G _ _ _ _ _ (pushed x y s t a i n A B P) W K) as [H D]
 end. split;[exact H|]. apply pop; assumption.
Qed.
Definition less x := Cmp Less (Var Local ix) (Var Local x) : exp 64.
Definition below x := Cmp Lower (Var Local ix) (Var Local x) : exp 64.
Definition guardTrue x e :=
 forall (s : state 64 F) i n, pair x s i n -> i <= n -> n < 2^63 ->
 enabled e s -> i < n.
Lemma signed_less x : guardTrue x (less x).
Proof.
 intros s i n [A B] I N (w&E&T&_). cbn [less eval] in E. rewrite A,B in E.
 cbn [ValWord word_cmp] in E. rewrite word_lt_Z,!w2i_n2w_pos in E
    by (change (words.INT_MIN 64) with (2^63); lia).
 destruct (Z.of_N i <? Z.of_N n)%Z eqn:G; [apply Z.ltb_lt in G;lia|].
 injection E as E;subst w;discriminate.
Qed.
Lemma unsigned_less x : guardTrue x (below x).
Proof.
 intros s i n [A B] I N (w&E&T&_). cbn [below eval] in E. rewrite A,B in E.
 cbn [ValWord word_cmp] in E. rewrite word_lo_w2n,!w2n_n2w in E.
 change (dimword 64) with (2^64) in E. rewrite !N.mod_small in E by lia.
 destruct (i <? n) eqn:G; [apply N.ltb_lt in G;exact G|].
 injection E as E; subst w;discriminate.
Qed.
End Steps.
