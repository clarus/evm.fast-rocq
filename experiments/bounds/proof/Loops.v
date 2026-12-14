(** Amortised bounds at a Pancake loop head. The potential is a function
    of the full current state. Re-entry and early exits are distinct. *)
From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Source.
Open Scope N_scope.

Section Rule.
Context {F : Type}.
Definition stays (r : option (result 64)) :=
 match r with None | Some panSem.Continue => True | _ => False end.
Definition enabled (e : exp 64) (s : state 64 F) :=
 exists w, eval s e = Some (Val (Word w)) /\ negb (bool_decide (w = n2w 0)) = true /\
  (clock s =? 0) = false.
Definition pays (e : exp 64) body (Inv : state 64 F -> Prop) (V : state 64 F -> N) :=
 forall s, Inv s -> enabled e s -> forall r u, evaluate (body,dec_clock s) = (r,u) ->
 clock s <= V s + clock u /\
 (stays r -> Inv u /\ V u + clock s <= V s + clock u).
Theorem loop_budget e p Inv V : pays e p Inv V ->
 forall s, Inv s ->
 clock s <= V s + clock (snd (evaluate (While e p,s))).
Proof.
 intros HP.
 assert (G : forall n s, clock s = n -> Inv s ->
   clock s <= V s + clock (snd (evaluate (While e p,s)))).
 { induction n as [n IH] using (well_founded_induction N.lt_wf_0).
   intros s C H. rewrite evaluate_unfold; cbn [evaluate_body].
   destruct (eval s e) as [[[w]| | ]|] eqn:E; try (cbn [snd]; lia).
   destruct (negb _) eqn:T; [|cbn [snd];lia].
   destruct (clock s =? 0) eqn:Z; [cbn [snd empty_locals clock set_locals];lia|].
   rewrite fix_clock_evaluate. destruct (evaluate (p,dec_clock s)) as [r u] eqn:U.
   destruct (HP s H (ex_intro _ w (conj E (conj T Z))) r u U) as [A B].
   pose proof (evaluate_clock _ _ _ _ U) as D. cbn [clock dec_clock set_clock] in D.
   apply N.eqb_neq in Z.
   assert (L : clock u < n) by lia.
   destruct r as [res|]; [destruct res|]; try (cbn [snd]; lia);
   destruct (B I) as [J K]; specialize (IH _ L u eq_refl J); lia. }
 intros s H; exact (G _ s eq_refl H).
Qed.

(** A per-iteration bound and a decreasing nonnegative rank suffice.
    The condition R>0 on enabled states also charges the final iteration. *)
Theorem ranked env e body b (Inv : state 64 F -> Prop) (R : state 64 F -> N) :
 @Cost F env body b ->
 (forall s, Inv s -> code s = env) ->
 (forall s, Inv s -> enabled e s -> 0 < R s) ->
 (forall s r u, Inv s -> enabled e s -> evaluate (body,dec_clock s) = (r,u) ->
    stays r -> Inv u /\ R u < R s) ->
 pays e body Inv (fun s => R s * (1+b)).
Proof.
 intros B H P D s A G r u E.
 specialize (B (dec_clock s) (H s A)); rewrite E in B.
 cbn [snd clock dec_clock set_clock] in B.
 specialize (P s A G); split; [nia|].
 intro K; destruct (D s r u A G E K) as [I T]; split; [exact I|nia].
Qed.
End Rule.
Print Assumptions loop_budget.
