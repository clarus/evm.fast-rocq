(** Bounded observation of the original recursive calls. Fuel bounds the depth
    of this observer. It never sets the simulated clock. *)
From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Source Fees.
Open Scope N_scope.
Local Open Scope fmap_scope.
From Candidate Require Import ChargedTrace.
Section Bounds.
Context {F : Type}.
Implicit Types (s u : state 64 F) (p q : prog 64).
Lemma inherit p s r u t :
 evaluate (p,s) = (r,u) -> code s = t -> code u = t.
Proof.
 intros E H. rewrite (same_code _ _ _ _ _ E eq_refl). exact H.
Qed.
Ltac prove_eval_lt := unfold eval_lt; cbn [fst snd psize clock dec_clock set_var set_locals set_clock] in *; lia.
Ltac large n :=
 exists (S n); intros [|fuel] Depth; [lia|]; cbn [walk invoke].
Ltac static_visit own p s :=
 match goal with Rule: Smaller _ _ _, Valid: code _ = _ |- _ =>
   destruct (Rule (p,s) ltac:(prove_eval_lt) own Valid) as (n&B);
   cbn [fst snd] in B
 end.
Lemma dec_visit t owner x sh e p s :
 Smaller t (Dec x sh e p) s -> code s = t -> bounds t owner (Dec x sh e p) s.
Proof.
 intros Rule V. unfold bounds. rewrite evaluate_unfold. cbn [evaluate_body].
 destruct (eval s e) as [v|] eqn:E; [|large O;rewrite E;try rewrite D;rewrite nilzero;cbn [snd];lia].
 destruct (bool_decide (sh = shape_of v)) eqn:D;[|large O;rewrite E;try rewrite D;rewrite nilzero;cbn [snd];lia].
 set (u:=set_locals (locals s |+ (x,v)) s).
 destruct (Rule (p,u) ltac:(unfold u;prove_eval_lt) owner V) as (n&B).
 cbn [fst snd] in B. destruct (evaluate (p,u)) as [r z] eqn:Ev.
 large n. rewrite E,D. specialize (B fuel ltac:(lia)). exact B.
Qed.
Lemma choose_visit t owner e p q s :
 Smaller t (If e p q) s -> code s = t -> bounds t owner (If e p q) s.
Proof.
 intros Rule V. unfold bounds. rewrite evaluate_unfold. cbn [evaluate_body].
 destruct (eval s e) as [[[w]| | ]|] eqn:E;try (large O;rewrite E;try rewrite D;rewrite nilzero;cbn [snd];lia).
 destruct (negb (bool_decide (w = n2w 0))) eqn:D.
 - static_visit owner p s. large n. rewrite E,D. specialize (B fuel ltac:(lia)). lia.
 - static_visit owner q s. large n. rewrite E,D. specialize (B fuel ltac:(lia)). lia.
Qed.
Lemma both_visit t owner p q s :
 Smaller t (Seq p q) s -> code s = t -> bounds t owner (Seq p q) s.
Proof.
 intros Rule V. unfold bounds. rewrite evaluate_unfold. cbn [evaluate_body].
 rewrite fix_clock_evaluate. static_visit owner p s.
 destruct (evaluate (p,s)) as [[r|] u] eqn:E; cbn [snd] in B.
 - large n. rewrite E,append_total. specialize (B fuel ltac:(lia)). rewrite nilzero. cbn [snd];lia.
 - pose proof (evaluate_clock _ _ _ _ E) as L.
   destruct (Rule (q,u) ltac:(prove_eval_lt) owner (inherit _ _ _ _ _ E V)) as (m&C).
   cbn [fst snd] in C. large (n+m)%nat. rewrite E,append_total.
   specialize (B fuel ltac:(lia)). specialize (C fuel ltac:(lia)). lia.
Qed.
End Bounds.
