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
Section Budget.
Context {F : Type}.
Definition Under x limit env p b :=
 forall (s : state 64 F), code s = env -> number x s <= limit ->
 clock s <= b + clock (snd (evaluate (p,s))).
Lemma under_seq x limit env p q a b :
 @Cost F env p a -> @keeps F x p -> Under x limit env q b ->
 Under x limit env (Seq p q) (a+b).
Proof.
 intros Hp P Hq s H T. specialize (Hp s H).
 rewrite evaluate_unfold; cbn [evaluate_body]. rewrite fix_clock_evaluate.
 destruct (evaluate (p,s)) as [r u] eqn:E.
 destruct r; [cbn [snd] in *; lia|].
 specialize (P _ _ _ E I). unfold same in P.
 assert (U : number x u <= limit) by (unfold number; rewrite P; exact T).
 specialize (Hq u (same_code env p s None u E H) U). cbn [snd] in *. lia.
Qed.
Ltac do_call env t f b S A s E :=
 rewrite evaluate_unfold; cbn [evaluate_body];
 match goal with |- context[match ?opt with _ => _ end] =>
   destruct opt as [args|]; [|cbn;lia];
   destruct (lookup_code (code s) f args) as [[p [loc ret]]|] eqn:G; [|cbn;lia];
   destruct (clock s =? 0) eqn:Z; [cbn [snd clock empty_locals set_locals];lia|];
   rewrite fix_clock_evaluate;
   let B := fresh "child" in
   pose proof (lookup_charge env t f b s args p loc ret S A E G) as B;
   destruct (evaluate (p,set_locals loc (dec_clock s))) as [res u] eqn:Er;
   cbn [snd] in B
 end.

Lemma under_deccall x limit env t f b y sh xs q c :
 x <> y -> @Sound F env t -> t f = Some b ->
 Under x limit env q c -> Under x limit env (DecCall y sh f xs q) (1+b+c).
Proof.
 intros N S A H s E T. do_call env t f b S A s E.
 match goal with Er : evaluate (?prog,?st) = (?r,?u) |- _ =>
   pose proof (same_code env prog st r u Er E) as Hu
 end.
 repeat match goal with
 | |- context[evaluate (q,?st)] =>
   let K := fresh "keep" in
   assert (K : number x st <= limit) by
    (unfold number; cbn [set_var set_locals locals]; rewrite FLOOKUP_UPDATE;
     destruct (decide (y=x)); [congruence|exact T]);
   specialize (H st Hu K); destruct (evaluate (q,st))
 | |- context[match ?z with _ => _ end] => destruct z
 end; cbn [snd clock empty_locals set_locals set_var] in *; lia.
Qed.
Lemma under_dec x limit env y sh e p b :
 x <> y -> Under x limit env p b -> Under x limit env (Dec y sh e p) b.
Proof.
 intros D H s E T. rewrite evaluate_unfold; cbn [evaluate_body].
 destruct (eval s e) as [v|]; [|cbn;lia].
 destruct (bool_decide _); [|cbn;lia].
 match goal with |- context[evaluate (p,?u)] =>
   assert (K : number x u <= limit) by
    (unfold number; cbn [set_var set_locals locals]; rewrite FLOOKUP_UPDATE;
     destruct (decide (y=x)); [congruence|exact T]);
   specialize (H u E K); destruct (evaluate (p,u)) as [r u']
 end. exact H.
Qed.
Lemma under_scaled x limit env y q b :
 Under y (limit * 64) env q b ->
 Under x limit env
   (Dec y One (Panop Mul [Var Local x; panLang.Const (n2w 64)]) q) b.
Proof.
 intros H s E T. rewrite evaluate_unfold; cbn [evaluate_body].
 unfold number in T. cbn [eval OPT_MMAP].
 destruct (FLOOKUP (locals s) x) as [[[w]| | ]|] eqn:G; [|exact (N.le_add_l _ _)|exact (N.le_add_l _ _)|exact (N.le_add_l _ _)].
 match goal with |- context[match ?opt with Some value => _ | None => _ end] =>
   change opt with (Some (ValWord (word_mul w (n2w 64))))
 end.
 cbn beta iota. destruct (bool_decide _); [|cbn;lia].
 match goal with |- context[evaluate (q,?st)] =>
   assert (K : number y st <= limit * 64) by
    (unfold number; cbn [set_var set_locals locals]; rewrite FLOOKUP_UPDATE;
     destruct (decide (y=y)); [|contradiction];
     change (w2n (word_mul w (n2w 64)) <= limit*64);
     unfold word_mul; rewrite w2n_n2w;
     eapply N.le_trans; [apply N.mod_le; discriminate|];
     change (w2n (n2w 64 : word 64)) with 64; lia);
   specialize (H st E K); destruct (evaluate (q,st)) as [r u]
 end. exact H.
Qed.
End Budget.
