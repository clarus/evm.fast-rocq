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
From Candidate Require Import Motion FlowCheck.
Ltac drop_error E := injection E as L U; subst;contradiction.
Section MotionSound.
Context {F : Type}.
Theorem sound up x p d : motion up x p = Some d -> @effect F up x p d.
Proof.
 revert d. induction p as [|y sh e p IH|k y e|y pop xs|a b| |a b|p A q B|e p A q B|e p A| | |
 k f xs|y sh f xs p IH| |id e|e|op kind y ad|op ad data| |]; intros d M;try solve [apply invoke;exact M];
 cbn [motion] in M; try discriminate.
 - injection M as M;subst. intros w s r u H E R. rewrite evaluate_unfold in E.
   injection E as L U;subst;(split;[reflexivity|exact H]).
 - unfold avoid in M. destruct (decide (y=x));[discriminate|]. apply bind;auto.
 - destruct k.
   + destruct (decide (y=x)).
     * subst y. destruct (recognize _ _ _) eqn:T;[|discriminate].
       apply recognize_ok in T. injection M as M;subst. apply shift_ok.
     * injection M as M;subst. intros w s r u H E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
       destruct (eval s e);[|drop_error E]. destruct (is_valid_value _ _ _ _);[|drop_error E].
       injection E as L U;subst. split;[reflexivity|apply fresh_scope;assumption].
   + injection M as M;subst. intros w s r u H E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
     destruct (eval s e);[|drop_error E]. destruct (is_valid_value _ _ _ _);[|drop_error E].
     injection E as L U;subst. split;[reflexivity|exact H].
 - unfold avoid in M. destruct (decide (y=x));[discriminate|].
   injection M as M;subst. intros w s r u H E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (OPT_MMAP _ _) as [vs|];[|drop_error E]. destruct (pan_primop _ _);[|drop_error E].
   destruct (is_valid_value _ _ _ _);[|drop_error E].
   injection E as L U;subst. split;[reflexivity|apply fresh_scope;assumption].
 - injection M as M;subst. apply no_store,word_store.
 - injection M as M;subst. apply no_store,byte_store.
 - destruct (motion up x p) as [a|],(motion up x q) as [b|];try (destruct a;discriminate);try (destruct b;discriminate);try discriminate.
   exact (through_seq _ _ _ _ _ _ _ (A a eq_refl) (B b eq_refl) M).
 - destruct (motion up x p) as [[|]|],(motion up x q) as [[|]|];try discriminate;
   injection M as M;subst;intros w s r u H E R;rewrite evaluate_unfold in E;cbn [evaluate_body] in E;
   destruct (eval s e) as [[[z]| | ]|];try (drop_error E);
   (destruct (negb _);[eapply A|eapply B];try reflexivity;eassumption).
 - destruct (motion up x p) as [[|]|];try discriminate.
   injection M as M;subst; apply through_loop,A;reflexivity.
 - unfold avoid in M. destruct (decide (y=x));[discriminate|]. apply bind_call;auto.
 - intros w s r u H E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (FLOOKUP _ _), (eval s e);try (drop_error E). destruct (_ && _)%bool;drop_error E.
 - intros w s r u H E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (eval s e);[destruct (_ <=? _)|];drop_error E.
 - destruct kind;[|discriminate]. unfold avoid in M.
   destruct (decide (y=x));[discriminate|]. injection M as M;subst.
   intros w s r u H E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (eval s ad) as [[[z]| | ]|];try (drop_error E).
   destruct (lookup_kvar _ _ _) as [[[z']| | ]|];try (drop_error E).
   unfold sh_mem_load in E.
   repeat match type of E with context[match ?h with _ => _ end] => destruct h end;
    try (drop_error E);injection E as L U;subst;(split;[reflexivity|apply fresh_scope;assumption]).
 - injection M as M;subst. intros w s r u H E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (eval s ad) as [[[z]| | ]|],(eval s data) as [[[z']| | ]|];try (drop_error E).
   unfold sh_mem_store in E.
   repeat match type of E with context[match ?h with _ => _ end] => destruct h end;
     try (drop_error E);injection E as L U;subst;(split;[reflexivity|exact H]).
 - injection M as M;subst. intros w s r u H E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (clock s =? 0);[drop_error E|]. injection E as L U;subst;(split;[reflexivity|exact H]).
 - injection M as M;subst. intros w s r u H E R. rewrite evaluate_unfold in E.
   injection E as L U;subst;(split;[reflexivity|exact H]).
Qed.
End MotionSound.
