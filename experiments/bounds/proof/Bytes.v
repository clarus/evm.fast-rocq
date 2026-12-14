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
From Candidate Require Import Progress Stride Gas.
Lemma bswap : enhanced (strlit "bswap64") = Some 0.
Proof. exact (eq_refl (Some 0) <: enhanced (strlit "bswap64") = Some 0). Qed.
Local Opaque installed enhanced.
Section Bytes.
Context {F : Type}.
Lemma at_pair x (s : state 64 F) i n :
 pair x s i n -> i <= n -> n < 2^63 -> number ix s = i.
Proof.
 intros [G _] H Z. unfold number. rewrite G. cbn [ValWord]. rewrite w2n_n2w.
 apply N.mod_small. change (dimword 64) with (2^64);lia.
Qed.
Theorem iterations x e p n b env :
 @guardTrue F x e -> @progress F x 1 p -> @Cost F env p b ->
 forall s : state 64 F, code s = env -> pair x s 0 n -> n < 2^63 ->
 clock s <= n*(1+b) + clock (snd (evaluate (While e p,s))).
Proof.
 intros G P H s C A B.
 set (Inv := fun v : state 64 F => code v = env /\ exists i, pair x v i n /\ i <= n).
 set (R := fun v : state 64 F => n - number ix v).
 assert (D : pays e p Inv (fun v => R v * (1+b))).
 { apply (ranked env); [exact H|intros v J; exact (proj1 J)| |].
   - intros v (_&i&I&L) E. unfold R. rewrite (at_pair _ _ _ _ I L B).
     pose proof (G _ _ _ I L B E). lia.
   - intros v r u (Z&i&I&L) E W K.
     pose proof (G _ _ _ I L B E) as T.
     destruct (P (dec_clock v) i n _ _ I W K) as [_ J]. split.
     + split; [exact (same_code env _ _ _ _ W Z)|]. exists (i+1). split; [exact J|lia].
     + unfold R. rewrite (at_pair _ _ _ _ I L B),(at_pair _ _ _ _ J ltac:(lia) B). lia. }
 assert (I : Inv s) by (split;[exact C|exists 0; split;[exact A|lia]]).
 pose proof (loop_budget _ _ _ _ D s I) as L. unfold R in L.
 rewrite (at_pair _ _ _ _ A ltac:(lia) B),N.sub_0_r in L. exact L.
Qed.
Definition fixed x n env p b :=
 forall (s : state 64 F), code s = env -> FLOOKUP (locals s) x = Some (ValWord (n2w n)) ->
 clock s <= b + clock (snd (evaluate (p,s))).
Lemma fixed_dec x n env y sh e p b :
 y<>x -> fixed x n env p b -> fixed x n env (Dec y sh e p) b.
Proof.
 intros D H s E T. rewrite evaluate_unfold; cbn [evaluate_body].
 destruct (eval s e) as [v|]; [|cbn;lia].
 destruct (bool_decide _); [|cbn;lia].
 match goal with |- context[evaluate (p,?u)] =>
   specialize (H u E ltac:(cbn [set_var set_locals locals]; rewrite FLOOKUP_UPDATE;
       destruct (decide (y=x)); [congruence|exact T]));
   destruct (evaluate (p,u))
 end. exact H.
Qed.
Lemma fixed_seq x n env p q a b :
 @Cost F env p a -> @keeps F x p -> fixed x n env q b ->
 fixed x n env (Seq p q) (a+b).
Proof.
 intros Hp P Hq s H T. specialize (Hp s H).
 rewrite evaluate_unfold; cbn [evaluate_body]. rewrite fix_clock_evaluate.
 destruct (evaluate (p,s)) as [r u] eqn:E.
 destruct r; [cbn [snd] in *; lia|].
 specialize (Hq u (same_code env p s None u E H) (eq_trans (P _ _ _ E I) T)).
 cbn [snd] in *. lia.
Qed.
Lemma init_sequence x n env e p q b c :
 ix<>x -> n < 2^63 -> @guardTrue F x e -> @progress F x 1 p ->
 @Cost F env p b -> @Cost F env q c ->
 fixed x n env (Dec ix One (panLang.Const (n2w 0)) (Seq (While e p) q)) (n*(1+b)+c).
Proof.
 intros Z N G P H Q s E T. rewrite evaluate_unfold; cbn [evaluate_body eval].
 destruct (bool_decide _); [|cbn;lia].
 match goal with |- context[evaluate (Seq _ _,?u)] =>
   assert (I : pair x u 0 n) by (split;[reflexivity|cbn [set_locals locals];rewrite FLOOKUP_UPDATE;
     destruct (decide (ix=x)); [congruence|exact T]]);
   pose proof (iterations _ _ _ _ _ _ G P H u E I N) as K;
   destruct (evaluate (Seq (While e p) q,u)) as [r w] eqn:R
 end.
 rewrite evaluate_unfold in R;cbn [evaluate_body] in R. rewrite fix_clock_evaluate in R.
 destruct (evaluate (While e p,_)) as [t v] eqn:W.
 specialize (Q v (same_code env _ _ _ _ W E)).
 destruct t; [|destruct (evaluate (q,v))]; injection R as A U;subst w;
 cbn [clock set_locals snd] in *;lia.
Qed.
Lemma zero_bytes n : n < 2^63 ->
 fixed lim n installed (routine guestFn_is_zero_bytes) n.
Proof.
 intro H. replace n with (n*(1+0)+0) at 2 by lia.
 cbn [routine guestFn_is_zero_bytes body].
 apply init_sequence; [discriminate|exact H|apply unsigned_less| | |].
 - apply prog_seq;[apply prog_if; [apply still_return|apply still_skip]|apply next_index; discriminate].
 - apply (charge_sound installed enhanced enhanced_sound);reflexivity.
 - apply zero_cost;exact I.
Qed.
End Bytes.
