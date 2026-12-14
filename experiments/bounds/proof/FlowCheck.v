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
From Candidate Require Import Motion.
Section Scope.
Context {F : Type}.
Implicit Types (s u : state 64 F) (p q : prog 64).
Lemma fresh_scope x y w s value : y<>x -> has x w s ->
 has x w (set_var y value s).
Proof.
 intros D H. unfold has. cbn [set_var locals set_locals]. rewrite FLOOKUP_UPDATE.
 destruct (decide (y=x));[contradiction|exact H].
Qed.
Lemma after_scope x y w s u : y<>x -> has x w u ->
 has x w (set_locals (res_var (locals u) (y,FLOOKUP (locals s) y)) u).
Proof.
 intros D H. unfold has. cbn [locals set_locals]. rewrite FLOOKUP_pan_res_var_thm.
 destruct (decide (x=y));[congruence|exact H].
Qed.
Ltac drop_error E := injection E as L U; subst;contradiction.
Lemma bind up x y sh e p d :
 y<>x -> @effect F up x p d -> @effect F up x (Dec y sh e p) d.
Proof.
 intros D A w s r u H E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|];[|drop_error E]. destruct (bool_decide _);[|drop_error E].
 destruct (evaluate (p,_)) as [t m] eqn:K. injection E as L U;subst r u.
 destruct (A _ _ _ _ (fresh_scope _ _ _ _ v D H) K R) as [T I].
 split;[exact T|apply after_scope;assumption].
Qed.
Ltac enter_body E s xs :=
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E;
 destruct (OPT_MMAP (eval s) xs) as [args|]; [|drop_error E];
 destruct (lookup_code _ _ _) as [[q [loc ret]]|]; [|drop_error E];
 destruct (clock s =? 0); [drop_error E|];
 rewrite fix_clock_evaluate in E;
 destruct (evaluate (q,_)) as [[[| | | |v|id v| ]|] m] eqn:G;try drop_error E.
Lemma bind_call up x y sh f xs p d :
 y<>x -> @effect F up x p d -> @effect F up x (DecCall y sh f xs p) d.
Proof.
 intros D A w s r u H E R. enter_body E s xs.
 destruct (_ && _)%bool;[|drop_error E].
 destruct (evaluate (p,_)) as [t z] eqn:K. injection E as L U;subst r u.
 pose proof (fresh_scope x y w (set_locals (locals s) m) v D H) as I.
 destruct (A _ _ _ _ I K R) as [T J]. split;[exact T|apply after_scope;assumption].
Qed.
Lemma invoke up x k f xs d : motion up x (Call k f xs) = Some d -> @effect F up x (Call k f xs) d.
Proof.
 intro A. destruct k as [[k [h|]]|];cbn [motion] in A.
 - destruct k as [[[|] y]|];destruct h as [id [y' p]];discriminate.
 - intros w s r u H E R. enter_body E s xs.
   destruct (negb _);[drop_error E|]. destruct k as [[kind y]|].
   + destruct (is_valid_value _ _ _ _);[|drop_error E]. injection E as L U;subst.
     destruct kind.
     * unfold avoid in A. destruct (decide (y=x));[discriminate|].
       injection A as A;subst. split;[reflexivity|]. apply fresh_scope;assumption.
     * injection A as A;subst. split;[reflexivity|exact H].
   + injection E as L U;injection A as A;subst. split;[reflexivity|exact H].
 - intros w s r u H E R. enter_body E s xs. destruct (negb _);drop_error E.
Qed.
End Scope.
