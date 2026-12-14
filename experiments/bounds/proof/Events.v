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
Section Phases.
Context {F : Type}.
Lemma phase_choose e p q : @phase F p -> @phase F q -> @phase F (If e p q).
Proof.
 intros A B s i n r u P H Z E.
 rewrite evaluate_unfold in E; cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|]; try (injection E as R U; subst; split; [lia|discriminate]).
 destruct (negb _); [eapply A|eapply B]; eassumption.
Qed.
Lemma phase_skip : @phase F Skip.
Proof.
 intros s i n r u P H Z E.
 rewrite evaluate_unfold in E; injection E as R U; subst; apply unchanged; auto.
Qed.
Lemma phase_return e : @phase F (panLang.Return e).
Proof.
 intros s i n r u P H Z E.
 rewrite evaluate_unfold in E; cbn [evaluate_body] in E.
 destruct (eval s e); [destruct (_ <=? _)|]; injection E as R U; subst; split;
 try discriminate; cbn [clock empty_locals set_locals]; lia.
Qed.

Definition routine (d : decl 64) := match d with Function f => body f | _ => Skip end.
Definition linear (p : prog 64) :=
 forall (s : state 64 F) n, FLOOKUP (locals s) lim = Some (ValWord (n2w n)) ->
 n+32 < 2^64 -> clock s <= n + clock (snd (evaluate (p,s))).
Lemma initial_loop p : @phase F p ->
 linear (Dec ix One (panLang.Const (n2w 0)) p).
Proof.
 intros L s n H Z. rewrite evaluate_unfold; cbn [evaluate_body eval].
 destruct (bool_decide _); [|cbn;lia].
 match goal with |- context[evaluate (p,?v)] =>
   assert (I : pos v 0 n) by (split; [reflexivity|exact H]);
   destruct (evaluate (p,v)) as [r t] eqn:G;
   destruct (L v 0 n r t I ltac:(lia) Z G) as [A _]
 end. cbn [snd clock set_locals] in *; lia.
Qed.
Ltac stores :=
 repeat first [apply store_end | apply store_seq; [apply word_store || apply byte_store|]].
Ltac prove_linear :=
 apply initial_loop;
 repeat first [apply phase_seq | apply phase_choose | apply phase_skip | apply phase_return
 | apply phase_loop with (k:=32); [lia|apply guard_chunk;lia|stores]
 | apply phase_loop with (k:=8); [lia|apply guard_chunk;lia|stores]
 | apply phase_loop with (k:=1); [lia|apply guard_remains|stores] ].
Theorem copy_linear : linear (routine guestFn_memcpy).
Proof. cbn [routine guestFn_memcpy body]. prove_linear. Qed.
Theorem zero_linear : linear (routine guestFn_memzero).
Proof. cbn [routine guestFn_memzero body]. prove_linear. Qed.
End Phases.
Print Assumptions copy_linear.
