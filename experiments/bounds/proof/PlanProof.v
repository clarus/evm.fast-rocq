(** Bounded observation of the original recursive calls. Fuel bounds det the depth
    of this observer. It never sets the simulated clock. *)
From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Source Fees.
Open Scope N_scope.
Local Open Scope fmap_scope.
From Candidate Require Import RankCost Loops.
From Candidate Require Import PlanVisit.
Section Bounds.
Context {F : Type} (det : @Detector F).
Implicit Types (s u : state 64 F) (p q : prog 64).
Ltac descent := unfold eval_lt; cbn [fst snd psize clock dec_clock set_var set_locals set_clock] in *; lia.
Ltac at_least n := exists (S n); intros [|fuel] Depth; [lia|]; cbn [walk invoke].
Variable DetectorSound:correct det.
Lemma repeat_visit t owner e p s :
 Smaller det t (While e p) s -> valid (code s) t -> bounds det t owner (While e p) s.
Proof.
 intros Rule V. unfold bounds. rewrite evaluate_unfold. cbn [evaluate_body base].
 destruct (eval s e) as [[[w]| | ]|] eqn:E;try (exists O;intros;cbn [snd];lia).
 destruct (negb (bool_decide (w = n2w 0))) eqn:D;[|exists O;intros;cbn [snd];lia].
 destruct (clock s =? 0) eqn:Z;[exists O;intros;cbn [snd clock empty_locals set_locals];lia|].
 pose proof (proj1 (N.eqb_neq _ _) Z) as Pos.
 rewrite fix_clock_evaluate.
 destruct (Rule (p,dec_clock s) ltac:(descent) owner V) as (n&B).
 cbn [fst snd] in B. destruct (evaluate (p,dec_clock s)) as [r u] eqn:T.
 pose proof (evaluate_clock _ _ _ _ T) as L.
 destruct (Rule (While e p,u) ltac:(descent) owner (inherit _ _ _ _ _ T V)) as (m&C).
 cbn [fst snd base clock dec_clock set_clock] in B,C.
 at_least (n+m)%nat. rewrite E,D,Z,T.
 specialize (B fuel ltac:(lia)). specialize (C fuel ltac:(lia)).
 destruct (det e p s) as [k|] eqn:K;cbn [reduce emit app total amount];rewrite append_total.
 - destruct (DetectorSound e p s k (ex_intro _ w (conj E (conj D Z))) K) as [P Q].
   assert (H : 1+base t p <= k*fee t p) by (unfold fee;nia).
   destruct r as [[]|];cbn [snd];try lia.
   all: destruct (Q _ _ T I) as (a&J&Lk);
        pose proof (discount det t owner e p u a fuel J);
        unfold fee in *;nia.
 - unfold fee. destruct r as [[]|];cbn [snd];lia.
Qed.
Ltac run_call Rule V s f xs t :=
 unfold bounds; rewrite evaluate_unfold; cbn [evaluate_body base];
 destruct (OPT_MMAP (eval s) xs) as [args|] eqn:Args; [|exists O;intros;cbn [snd];lia];
 destruct (lookup_code (code s) f args) as [[p [loc ret]]|] eqn:Look;[|exists O;intros;cbn [snd];lia];
 destruct (clock s =? 0) eqn:Z;[exists O;intros;cbn [snd clock empty_locals set_locals];lia|];
 pose proof (proj1 (N.eqb_neq _ _) Z) as Pos;
 rewrite fix_clock_evaluate;
 pose proof (priced_lookup t _ _ _ _ _ _ V Look) as Price;
 destruct (Rule (p,set_locals loc (dec_clock s)) ltac:(descent) f V) as (n&B);
 cbn [fst snd] in B;
 destruct (evaluate (p,set_locals loc (dec_clock s))) as [r u] eqn:T;
 cbn [snd clock set_locals dec_clock set_clock] in B;
 pose proof (evaluate_clock _ _ _ _ T) as L;
 pose proof (inherit _ _ _ _ _ T V) as U.
Lemma dec_call_visit t owner x sh f xs q s :
 Smaller det t (DecCall x sh f xs q) s -> valid (code s) t -> bounds det t owner (DecCall x sh f xs q) s.
Proof.
 intros Rule V. run_call Rule V s f xs t.
 destruct r as [[| | | |v| | ]|]. 5: shelve. all: at_least n; unfold invoke; rewrite Args,Look,Z,T,append_total;specialize (B fuel ltac:(lia)); cbn [total snd clock empty_locals set_locals];lia. Unshelve.
 destruct (andb (bool_decide (shape_of v = sh)) (bool_decide (shape_of v = ret))) eqn:A.
 - set (w:=set_var x v (set_locals (locals s) u)).
   destruct (Rule (q,w) ltac:(unfold w;descent) owner U) as (m&C).
   cbn [fst snd] in C. destruct (evaluate (q,w)) as [result last] eqn:H.
   at_least (n+m)%nat. unfold invoke. rewrite Args,Look,Z,T,append_total. specialize (B fuel ltac:(lia)). rewrite A. fold w.
   specialize (C fuel ltac:(lia)). unfold w in C |- *.
   cbn [snd clock set_var set_locals] in C |- *. lia.
 - at_least n. unfold invoke. rewrite Args,Look,Z,T,append_total. specialize (B fuel ltac:(lia)). rewrite A. cbn [total snd];lia.
Qed.
Lemma call_visit t owner k f xs s :
 Smaller det t (Call k f xs) s -> valid (code s) t -> bounds det t owner (Call k f xs) s.
Proof.
 intros Rule V. run_call Rule V s f xs t.
 destruct r as [[| | | |v|id v| ]|].
 6: shelve.
 all: at_least n; unfold invoke; rewrite Args,Look,Z,T,append_total;specialize (B fuel ltac:(lia));
  cbn [total snd clock empty_locals set_locals];try lia.
 destruct (negb (bool_decide (shape_of v = ret)));[cbn [snd];lia|].
 destruct k as [[[[rk rt]|] h]|];try (cbn [snd clock set_locals empty_locals];lia).
 destruct (is_valid_value s rk rt v);cbn [snd clock];try rewrite kvar_clock;cbn [clock set_locals];lia.
 Unshelve.
 destruct k as [[rv [[d [x q]]|]]|].
 2,3: at_least n; unfold invoke; rewrite Args,Look,Z,T,append_total;specialize (B fuel ltac:(lia));
    cbn [total snd clock empty_locals set_locals];lia.
 destruct (bool_decide (id=d)) eqn:Hd.
 2: { at_least n; unfold invoke; rewrite Args,Look,Z,T,append_total,Hd;specialize (B fuel ltac:(lia));
      cbn [total snd clock empty_locals set_locals];lia. }
 destruct (FLOOKUP (eshapes s) id) as [sh|] eqn:Es.
 2: { at_least n; unfold invoke; rewrite Args,Look,Z,T,append_total,Hd,Es;specialize (B fuel ltac:(lia));
      cbn [total snd];lia. }
 destruct (andb (bool_decide (shape_of v = sh)) (is_valid_value s Local x v)) eqn:A.
 2: { at_least n; unfold invoke; rewrite Args,Look,Z,T,append_total,Hd,Es,A;specialize (B fuel ltac:(lia));
      cbn [total snd];lia. }
 destruct (Rule (q,set_var x v (set_locals (locals s) u)) ltac:(descent) owner U) as (m&C).
 cbn [fst snd] in C.
 at_least (n+m)%nat. unfold invoke. rewrite Args,Look,Z,T,append_total,Hd,Es,A.
 specialize (B fuel ltac:(lia)). specialize (C fuel ltac:(lia)).
 cbn [snd clock set_var set_locals] in C |- *. lia.
Qed.
Theorem account t : forall x:prog 64 * state 64 F,
 forall f, valid (code (snd x)) t -> bounds det t f (fst x) (snd x).
Proof.
 intros x;induction x as [[p s] IH] using (well_founded_induction eval_lt_wf).
 intros f V. cbn [fst snd] in *.
 assert (R : Smaller det t p s) by exact IH. clear IH.
 destruct p.
 all: try solve [apply dec_visit;assumption|apply choose_visit;assumption|apply both_visit;assumption|
   apply repeat_visit;assumption|apply call_visit;assumption|apply dec_call_visit;assumption].
 all: try solve [exists O;intros;cbn [base];rewrite evaluate_unfold; cbn [evaluate_body];destruct (_ =? 0);cbn [snd clock set_locals empty_locals dec_clock set_clock];lia].
 all: match goal with |- bounds _ _ _ ?p _ =>
   pose proof (@zero_cost F (code s) p I s eq_refl) as Z;
   exists O;intros;lia end.
Qed.
End Bounds.
