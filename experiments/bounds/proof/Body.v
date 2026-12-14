(** Local accounting invariant for memcpy and memzero. Work on a path
    that fails before its next store is included. *)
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
From Candidate Require Import Source.
Open Scope hol_string_scope.
Open Scope N_scope.
Definition ix := strlit "i".
Definition lim := strlit "n".
Definition inc k : exp 64 := Op Add [Var Local ix;panLang.Const (n2w k)].
Definition chunk k : exp 64 := Cmp NotLower (Var Local lim) (inc k).
Definition remains : exp 64 := Cmp Lower (Var Local ix) (Var Local lim).
Section Body.
Context {F : Type}.
Definition pos (s : state 64 F) i n :=
 FLOOKUP (locals s) ix = Some (ValWord (n2w i)) /\
 FLOOKUP (locals s) lim = Some (ValWord (n2w n)).
Definition storeStep k (p : prog 64) :=
 forall s i n r u, pos s i n -> evaluate (p,s) = (r,u) ->
 clock u = clock s /\ r <> Some panSem.Continue /\ r <> Some panSem.Break /\
 (r = None -> pos u (i+k) n).
Lemma eval_inc s i n k : pos s i n -> eval s (inc k) = Some (ValWord (n2w (i+k))).
Proof.
 intros [G _]. unfold inc. cbn [eval OPT_MMAP]. rewrite G.
 change (Some (ValWord (word_add (n2w i) (word_add (n2w k) (n2w 0)))) =
   Some (ValWord (n2w (i+k))) :> option (v 64)).
 rewrite (proj1 WORD_ADD_0), word_add_n2w. reflexivity.
Qed.
Lemma store_end k : storeStep k (Assign Local ix (inc k)).
Proof.
 intros s i n r u G E. rewrite evaluate_unfold in E; cbn [evaluate_body] in E.
 rewrite (eval_inc _ _ _ k G) in E. destruct (is_valid_value _ _ _ _); injection E as R U; subst r u;
 split; [reflexivity| |reflexivity|]; split; try discriminate; split; try discriminate; intro H; try discriminate.
 split; [reflexivity|exact (proj2 G)].
Qed.
Definition plain (p : prog 64) :=
 forall (s : state 64 F) r u, evaluate (p,s) = (r,u) ->
 clock u = clock s /\ locals u = locals s /\
 r <> Some panSem.Continue /\ r <> Some panSem.Break.
Ltac plain_store :=
 intros s r u E; rewrite evaluate_unfold in E; cbn [evaluate_body] in E;
 repeat match type of E with context[match ?z with _ => _ end] => destruct z end;
 injection E as R U; subst; repeat split; discriminate.
Lemma word_store a b : plain (Store a b).
Proof. plain_store. Qed.
Lemma byte_store a b : plain (StoreByte a b).
Proof. plain_store. Qed.
Lemma store_seq k p q : plain p -> storeStep k q -> storeStep k (Seq p q).
Proof.
 intros P Q s i n r u I E. rewrite evaluate_unfold in E; cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [z v] eqn:G.
 destruct (P _ _ _ G) as [C [L [D B]]]. destruct z.
 - injection E as R U; subst; auto; repeat split; try assumption; discriminate.
 - assert (J : pos v i n) by (unfold pos; rewrite L; exact I).
   rewrite <- C. exact (Q _ _ _ _ _ J E).
Qed.
End Body.
