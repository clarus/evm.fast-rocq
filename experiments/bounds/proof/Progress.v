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
Section Count.
Context {F : Type}.
Definition pair x (s : state 64 F) i n :=
 FLOOKUP (locals s) ix = Some (ValWord (n2w i)) /\
 FLOOKUP (locals s) x = Some (ValWord (n2w n)).
Definition progress x k (p : prog 64) :=
 forall s i n r u, pair x s i n -> evaluate (p,s) = (r,u) -> stays r ->
 r = None /\ pair x u (i+k) n.
Lemma next_index x : ix <> x -> progress x 1 (Assign Local ix (inc 1)).
Proof.
 intros D s i n r u [A B] E K.
 assert (G : eval s (inc 1) = Some (ValWord (n2w (i+1)))).
 { unfold inc. cbn [eval OPT_MMAP]. rewrite A.
   change (Some (ValWord (word_add (n2w i) (word_add (n2w 1) (n2w 0)))) =
   Some (ValWord (n2w (i+1))) :> option (v 64)).
   rewrite (proj1 WORD_ADD_0), word_add_n2w. reflexivity. }
 rewrite evaluate_unfold in E; cbn [evaluate_body] in E. rewrite G in E.
 destruct (is_valid_value _ _ _ _); injection E as R U; subst r u; [|contradiction].
 split; [reflexivity|]. split; [reflexivity|].
 cbn [set_var locals set_locals]. rewrite FLOOKUP_UPDATE. destruct (decide (ix=x)); congruence.
Qed.
Lemma no_change x p : @keeps F ix p -> @keeps F x p ->
 (forall (s : state 64 F) u, evaluate (p,s) <> (Some panSem.Continue,u)) -> progress x 0 p.
Proof.
 intros A B C s i n r u [I X] E K. split.
 - destruct r as [v|]; [destruct v;try contradiction;exfalso;eapply C;eassumption|reflexivity].
 - rewrite N.add_0_r. unfold pair. rewrite (A _ _ _ E K),(B _ _ _ E K). auto.
Qed.
Lemma still_skip x : progress x 0 Skip.
Proof.
 intros s i n r u G E K. rewrite evaluate_unfold in E. injection E as R U;subst.
 rewrite N.add_0_r; auto.
Qed.
Lemma still_return x e : progress x 0 (panLang.Return e).
Proof.
 intros s i n r u G E K. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e);[destruct (_ <=? _)|]; injection E as R U;subst;contradiction.
Qed.
Lemma still_store x e d : progress x 0 (Store e d).
Proof.
 intros s i n r u G E K. destruct (word_store _ _ _ _ _ E) as (_&L&N&_).
 rewrite N.add_0_r. unfold pair. rewrite L. split;[|exact G].
 destruct r as [v|]; [destruct v;contradiction|reflexivity].
Qed.
Lemma still_assign x y e : y <> ix -> y <> x ->
 progress x 0 (Assign Local y e).
Proof.
 intros A B s i n r u G E K. rewrite evaluate_unfold in E; cbn [evaluate_body] in E.
 destruct (eval s e) as [v|]; [|injection E as R U;subst;contradiction].
 destruct (is_valid_value _ _ _ _); injection E as R U;subst;[|contradiction].
 rewrite N.add_0_r. split;[reflexivity|]. unfold pair.
 cbn [locals set_kvar set_locals set_var]. rewrite !FLOOKUP_UPDATE.
 destruct (decide (y=ix)),(decide (y=x));auto;congruence.
Qed.
Lemma still_call x f xs : progress x 0 (Call (Some (None,None)) f xs).
Proof.
 apply no_change;[apply call_keeps|apply call_keeps|].
 intros s u E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 match type of E with context[match ?opt with _ => _ end] => destruct opt as [vs|] end; [|discriminate].
 destruct (lookup_code _ _ _) as [[p [lc sh]]|]; [|discriminate].
 destruct (clock s =? 0); [discriminate|].
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,_)) as [[v|] st];
 [destruct v|]; try discriminate.
 destruct (negb _); discriminate.
Qed.
Lemma prog_seq x k p q : progress x 0 p -> progress x k q -> progress x k (Seq p q).
Proof.
 intros A B s i n r u P E K. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [[z|] m] eqn:G.
 - injection E as R U; subst. destruct (A _ _ _ _ _ P G K) as [D _]. discriminate.
 - destruct (A _ _ _ _ _ P G I) as [_ T]. rewrite N.add_0_r in T.
   exact (B _ _ _ _ _ T E K).
Qed.
Lemma prog_if x k e p q : progress x k p -> progress x k q -> progress x k (If e p q).
Proof.
 intros A B s i n r u P E K. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|]; try (injection E as R U;subst; contradiction).
 destruct (negb _); [eapply A|eapply B]; eassumption.
Qed.
End Count.
