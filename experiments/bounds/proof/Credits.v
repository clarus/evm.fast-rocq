From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Body Loops.
Open Scope N_scope.
Local Open Scope fmap_scope.
From Candidate Require Import Motion MotionProof ReachGuard.
Inductive Strategy :=
| Rise : bool -> varname -> exp 64 -> Strategy
| Fall : bool -> varname -> exp 64 -> Strategy.
Definition steps up (e:exp 64) p :=
 match e with Var Local x => match motion up x p with Some true => Some x | _ => None end
 | _ => None end.
Definition choose signed l h p :=
 match steps unitUp l p with
 | Some x => Some (Rise signed x h)
 | None => match steps MinusOne h p with Some x => Some (Fall signed x l) | _ => None end
 end.
Definition plan (e:exp 64) p :=
 match e with
 | Cmp Less l h => choose true l h p
 | Cmp Lower l h => choose false l h p
 | _ => None end.
Lemma steps_spec up e p x : steps up e p = Some x ->
 e = Var Local x /\ motion up x p = Some true.
Proof.
 destruct e;try discriminate. destruct v;try discriminate.
 cbn [steps]. destruct (motion _ _ _) as [[|]|] eqn:E;try discriminate.
 intro H;injection H as H;subst;auto.
Qed.
Section Rule.
Context {F : Type}.
Implicit Types (s u : state 64 F) (p : prog 64) (e z : exp 64).
Definition value signed x s :=
 match FLOOKUP (locals s) x with Some (Val (Word w)) => index signed w | _ => 0 end.
Definition credit c p s :=
 match c with
 | Rise signed x e => end_index signed p e s last - value signed x s
 | Fall signed x e => value signed x s - end_index signed p e s 0 end.
Lemma value_has signed s x w : has x w s -> value signed x s = index signed w.
Proof. unfold has,value;intros H;rewrite H;reflexivity. Qed.
Lemma credit_cap c p s : credit c p s <= last.
Proof.
 destruct c;cbn [credit].
 - unfold end_index. destruct (fixed _ _);[|lia].
   destruct (eval s _) as [[[a]| | ]|];try lia. pose proof (span b a);lia.
 - unfold value. destruct (FLOOKUP _ _) as [[[a]| | ]|];try lia.
   pose proof (span b a);lia.
Qed.
Definition budget_ok c p e :=
 forall s, enabled e s ->
  0 < credit c p s /\
  forall r u, evaluate (p,dec_clock s) = (r,u) -> stays r ->
  credit c p u < credit c p s.
Lemma rise signed x e p : motion unitUp x p = Some true ->
 budget_ok (Rise signed x e) p (Cmp (comparison signed) (Var Local x) e).
Proof.
 intros M s G. destruct (test _ _ _ _ G) as (a&b&A&B&L).
 cbn [credit]. rewrite (value_has signed s x a A).
 assert (K : index signed b <= end_index signed p e s last).
 { unfold end_index;rewrite B. destruct (fixed _ _);[reflexivity|apply span]. }
 split;[lia|]. intros r u E T.
 assert (R : returns r) by (destruct r as [[]|];try contradiction;exact I).
 destruct (sound unitUp _ p _ M a (dec_clock s) _ _ A E R) as [_ H].
 rewrite (stable _ _ _ _ _ _ _ _ B E T),(value_has _ _ _ _ H).
 cbn [change_word unitUp]. pose proof (span signed b). rewrite advance by lia. lia.
Qed.
Lemma fall signed x e p : motion MinusOne x p = Some true ->
 budget_ok (Fall signed x e) p (Cmp (comparison signed) e (Var Local x)).
Proof.
 intros M s G. destruct (test _ _ _ _ G) as (a&b&A&B&L).
 cbn [credit]. rewrite (value_has signed s x b B).
 assert (K : end_index signed p e s 0 <= index signed a).
 { unfold end_index;rewrite A. destruct (fixed _ _);[reflexivity|lia]. }
 split;[lia|]. intros r u E T.
 assert (R : returns r) by (destruct r as [[]|];try contradiction;exact I).
 destruct (sound MinusOne _ p _ M b (dec_clock s) _ _ B E R) as [_ H].
 rewrite (stable _ _ _ _ _ _ _ _ A E T),(value_has _ _ _ _ H).
 cbn [change_word unitUp]. pose proof (retreat signed b ltac:(lia)). lia.
Qed.
Lemma choose_ok signed e z p c : choose signed e z p = Some c ->
 budget_ok c p (Cmp (comparison signed) e z).
Proof.
 unfold choose. destruct (steps unitUp _ _) as [x|] eqn:L.
 - intros H. injection H as H. destruct (steps_spec _ _ _ _ L);subst;apply rise;assumption.
 - destruct (steps MinusOne _ _) as [x|] eqn:B;[|discriminate].
   intros H. injection H as H. destruct (steps_spec _ _ _ _ B);subst;apply fall;assumption.
Qed.
Theorem certified e p c : plan e p = Some c -> budget_ok c p e.
Proof.
 destruct e;try discriminate. destruct c0;try discriminate.
 - apply (choose_ok false).
 - apply (choose_ok true).
Qed.
End Rule.
