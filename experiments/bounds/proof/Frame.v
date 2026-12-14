(** A callee returning without a result destination restores the caller's
    locals. We use this to bound counters without analysing the callee. *)
From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Loops.
Open Scope N_scope.
Fixpoint preserves (x : varname) (p : prog 64) : bool :=
 match p with
 | Seq l r | If _ l r => preserves x l && preserves x r
 | Dec y _ _ b => if decide (y=x) then true else preserves x b
 | Assign Local y _ => if decide (y=x) then false else true
 | Call (Some (None,None)) _ _ | Skip | Assign Global _ _ => true
 | _ => false
 end.
Section Frame.
Context {F : Type}.
Definition same x (s u : state 64 F) := FLOOKUP (locals u) x = FLOOKUP (locals s) x.
Definition keeps x (p : prog 64) :=
 forall s r u, evaluate (p,s) = (r,u) -> stays r -> same x s u.
Lemma sequence x l r : keeps x l -> keeps x r -> keeps x (Seq l r).
Proof.
 intros A B s res u E K. rewrite evaluate_unfold in E; cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (l,s)) as [t m] eqn:G.
 destruct t.
 - injection E as E1 E2; subst; eapply A; eassumption.
 - exact (eq_trans (B m res u E K) (A s _ _ G I)).
Qed.
Lemma choose x e p q : keeps x p -> keeps x q -> keeps x (If e p q).
Proof.
 intros A B s r u E K. rewrite evaluate_unfold in E; cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|]; try (inversion E; reflexivity).
 destruct (negb _); [eapply A|eapply B]; eassumption.
Qed.
Lemma declared x y sh e p : (x<>y -> keeps x p) -> keeps x (Dec y sh e p).
Proof.
 intros A s r u E K. rewrite evaluate_unfold in E; cbn [evaluate_body] in E.
 destruct (eval s e) as [v|]; [|inversion E; reflexivity].
 destruct (bool_decide _); [|inversion E;reflexivity].
 destruct (evaluate (p,_)) as [q m] eqn:G. injection E as E1 E2; subst q u.
 change (FLOOKUP (res_var (locals m) (y,FLOOKUP (locals s) y)) x = FLOOKUP (locals s) x). rewrite FLOOKUP_pan_res_var_thm.
 destruct (decide (x=y)) as [J|J]; [subst;reflexivity|].
 specialize (A J _ _ _ G K). unfold same in A.
 cbn [locals set_locals] in A. rewrite FLOOKUP_UPDATE in A.
 destruct (decide (y=x)); congruence.
Qed.
Lemma call_keeps x f args : keeps x (Call (Some (None,None)) f args).
Proof.
 intros s r u E K. rewrite evaluate_unfold in E; cbn [evaluate_body] in E.
 match type of E with context[match ?opt with _ => _ end] => destruct opt as [vs|] end; [|inversion E; reflexivity].
 destruct (lookup_code _ _ _) as [[p [lc sh]]|]; [|inversion E; reflexivity].
 destruct (clock s =? 0); [inversion E; subst; contradiction|].
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,_)) as [[v|] st];
 [destruct v|]; try (inversion E; subst; contradiction).
 destruct (negb _); inversion E; subst; [contradiction|reflexivity].
Qed.
Theorem preserves_ok x p : preserves x p = true -> keeps x p.
Proof.
 induction p as [|y sh e p IH|k y e| | | | |l A r B|e l A r B| | | |
 k f xs| | | | | | | |]; cbn [preserves]; try discriminate.
 - intros _ s r u E K. rewrite evaluate_unfold in E; inversion E; reflexivity.
 - intro G. apply declared. intro J; apply IH. destruct (decide (y=x)); congruence.
 - destruct k; intros H s r u E K; rewrite evaluate_unfold in E; cbn [evaluate_body] in E;
   destruct (eval s e) as [w|]; try (inversion E; reflexivity);
   destruct (is_valid_value _ _ _ _); inversion E; subst; try reflexivity.
   unfold same; cbn [set_kvar set_var set_locals locals]; rewrite FLOOKUP_UPDATE.
   destruct (decide (y=x)); congruence.
 - rewrite Bool.andb_true_iff; intros [H G]; apply sequence; auto.
 - rewrite Bool.andb_true_iff; intros [H G]; apply choose; auto.
 - destruct k as [[[dest|] [handler|]]|]; try discriminate. intros; apply call_keeps.
Qed.
End Frame.
