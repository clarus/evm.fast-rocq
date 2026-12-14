(** Source budgets bound the clock actually consumed, including failing paths. *)
From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
Open Scope N_scope.

Definition Env := fmap funname (list (varname * shape) * (prog 64 * shape)).
Definition Table := funname -> option N.
Definition joinCost (op : N -> N -> N) (a b : option N) :=
 match a,b with Some x, Some y => Some (op x y) | _,_ => None end.
Definition enter (a : option N) := joinCost N.add (Some 1) a.

(** Failure to analyse propagates explicitly. A loop needs a separate invariant. *)
Fixpoint charge (t : Table) (p : prog 64) : option N :=
 match p with
 | Dec _ _ _ a => charge t a
 | Seq a b => joinCost N.add (charge t a) (charge t b)
 | If _ a b => joinCost N.max (charge t a) (charge t b)
 | While _ _ => None
 | Call (Some (_,Some _)) _ _ => None
 | Call _ f _ => enter (t f)
 | DecCall _ _ f _ a => joinCost N.add (enter (t f)) (charge t a)
 | Tick => Some 1
 | _ => Some 0
 end.

Section Bounds.
Context {F : Type} (env : Env).
Definition Cost (p : prog 64) (b : N) :=
 forall s : state 64 F, code s = env ->
 clock s <= b + clock (snd (evaluate (p,s))).
Definition Sound (t : Table) := forall f b, t f = Some b ->
 forall (args : list (v 64)) p loc ret, lookup_code env f args = Some (p,(loc,ret)) -> Cost p b.

Lemma same_code p (s : state 64 F) r s' :
 evaluate (p,s) = (r,s') -> code s = env -> code s' = env.
Proof.
 intros E H. pose proof (evaluate_invariants p s r s' E) as (_&_&_&_&_&_&G&_).
 exact (eq_trans G H).
Qed.
Lemma compose p q a b : Cost p a -> Cost q b -> Cost (Seq p q) (a+b).
Proof.
 intros Hp Hq s H. specialize (Hp s H).
 rewrite evaluate_unfold; cbn [evaluate_body]. rewrite fix_clock_evaluate.
 destruct (evaluate (p,s)) as [r u] eqn:E.
 specialize (Hq u (same_code p s r u E H)).
 destruct r; cbn [snd] in *; lia.
Qed.
Lemma kvar_clock k x v (s : state 64 F) : clock (set_kvar k x v s) = clock s.
Proof. destruct k; reflexivity. Qed.

Ltac leaves :=
 repeat match goal with
 | |- context[match ?z with _ => _ end] => destruct z
 end;
 cbn [snd clock set_locals set_globals set_clock set_memory set_ffi empty_locals
   set_var set_global dec_clock]; try rewrite kvar_clock; try lia.
Lemma dec_bound x sh e p b : Cost p b -> Cost (Dec x sh e p) b.
Proof.
 intros H s E. rewrite evaluate_unfold; cbn [evaluate_body].
 destruct (eval s e) as [v|]; [|cbn;lia].
 destruct (bool_decide (sh = shape_of v)); [|cbn;lia].
 match goal with |- context[evaluate (p,?u)] =>
   specialize (H u E); destruct (evaluate (p,u)) as [r u']
 end. exact H.
Qed.
Lemma choose e p q a b : Cost p a -> Cost q b -> Cost (If e p q) (N.max a b).
Proof.
 intros Hp Hq s H. specialize (Hp s H); specialize (Hq s H).
 rewrite evaluate_unfold; cbn [evaluate_body]. leaves.
Qed.
Lemma lookup_charge t f b (s : state 64 F) args p loc ret :
 Sound t -> t f = Some b -> code s = env ->
 lookup_code (code s) f args = Some (p,(loc,ret)) ->
 clock s <= 1+b+clock (snd (evaluate (p,set_locals loc (dec_clock s)))).
Proof.
 intros S A E H. rewrite E in H.
 pose proof (S f b A args p loc ret H (set_locals loc (dec_clock s)) E) as G.
 cbn [clock set_locals dec_clock set_clock] in G. lia.
Qed.

Ltac do_call t f b S A s E :=
 rewrite evaluate_unfold; cbn [evaluate_body];
 match goal with |- context[match ?opt with _ => _ end] =>
   destruct opt as [args|]; [|cbn;lia];
   destruct (lookup_code (code s) f args) as [[p [loc ret]]|] eqn:G; [|cbn;lia];
   destruct (clock s =? 0) eqn:Z; [cbn [snd clock empty_locals set_locals];lia|];
   rewrite fix_clock_evaluate;
   let B := fresh "child" in
   pose proof (lookup_charge t f b s args p loc ret S A E G) as B;
   destruct (evaluate (p,set_locals loc (dec_clock s))) as [res u] eqn:Er;
   cbn [snd] in B
 end.

Lemma call_bound t f b k xs : Sound t -> t f = Some b ->
 (match k with Some (_,Some _) => False | _ => True end) ->
 Cost (Call k f xs) (1+b).
Proof.
 intros S A H s E. do_call t f b S A s E.
 destruct k as [[rk [handler|]]|]; try contradiction; leaves.
 all: try (progress cbn [snd clock set_locals empty_locals]; lia).
Qed.
Lemma dec_call_bound t f b x sh xs q c : Sound t -> t f = Some b ->
 Cost q c -> Cost (DecCall x sh f xs q) (1+b+c).
Proof.
 intros S A H s E. do_call t f b S A s E.
 match goal with Er : evaluate (?prog,?st) = (?r,?u) |- _ =>
   pose proof (same_code prog st r u Er E) as Hu
 end.
 repeat match goal with
 | |- context[evaluate (q,?st)] => specialize (H st Hu); destruct (evaluate (q,st))
 | |- context[match ?z with _ => _ end] => destruct z
 end; cbn [snd clock empty_locals set_locals set_var] in *; lia.
Qed.
Lemma zero_cost p :
 (match p with
 | Skip | Assign _ _ _ | Primitive _ _ _ | Store _ _ | Store32 _ _ | StoreByte _ _
 | panLang.Break | panLang.Continue | panLang.ExtCall _ _ _ _ _ | Raise _ _
 | panLang.Return _ | ShMemLoad _ _ _ _ | ShMemStore _ _ _ | Annot _ _ => True
 | _ => False end) -> Cost p 0.
Proof.
 destruct p; try contradiction; intros _ s _; rewrite evaluate_unfold;
 cbn [evaluate_body]; unfold sh_mem_load,sh_mem_store; leaves.
Qed.
Theorem charge_sound t : Sound t ->
 forall p b, charge t p = Some b -> Cost p b.
Proof.
 intro S. induction p as [|x sh e q IH| | | | | |u IHu w IHw|e u IHu w IHw| | | |
 k f xs|x sh f xs q IH| | | | | | |]; intros b E; cbn [charge] in E;
 try (inversion E; subst; apply zero_cost; exact I).
 - apply dec_bound; auto.
 - destruct (charge t u) as [a|],(charge t w) as [c|]; inversion E; subst.
   apply compose; auto.
 - destruct (charge t u) as [a|],(charge t w) as [c|]; inversion E; subst.
   apply choose; auto.
 - destruct k as [[rk [handler|]]|]; try discriminate;
   destruct (t f) as [a|] eqn:G; inversion E; subst;
   eapply call_bound; [exact S|exact G|exact I|exact S|exact G|exact I].
 - destruct (t f) as [a|] eqn:G; destruct (charge t q) as [c|]; inversion E; subst.
   eapply dec_call_bound; [exact S|exact G|auto].
 - inversion E; subst; intros s _. rewrite evaluate_unfold; cbn [evaluate_body]; leaves.
Qed.
End Bounds.
Print Assumptions charge_sound.
