From Galette Require Import Base Classical.
From Galette.HOL.src.n_bit Require Import words alignment.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From InitE.Guest Require Import Ast HostMemory GasLimit.
From InitE.InitE Require Import SourceSemantics Observations.
From Candidate Require Import Source Guest CertificateTable Events Body Guard Witness Scalar Counter Frame Caps.
From Candidate Require Import Loops Motion MotionProof ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import Tight.
Open Scope hol_string_scope.
Open Scope N_scope.
From Candidate.Round Require Import Mapped Charge WordData Under Contract Invoke Carried AtZero.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Implicit Types (P Q:VM->Prop).
Definition normal P p Q := forall s t,proper s -> P s -> evaluate (p,s)=(None,t) -> Q t.
Lemma chain P Q (R:Next) p q : normal P p Q -> normal Q q R -> normal P (Seq p q) R.
Proof.
 intros A B s t C H E. destruct (AtZero.join _ _ _ _ E) as [u [F G]].
 exact (B u t (proper_end _ _ _ _ F C) (A _ _ C H F) G).
Qed.
Lemma track P Q p q a b : bound p a -> normal P p Q -> under Q q b -> under P (Seq p q) (a+b).
Proof. apply then_under. Qed.
Lemma call P Q f xs a (S:VM->Result) :
 (forall s,proper s -> P s -> target s f xs a (S s)) ->
 (forall s v t,P s -> S s v t -> Q (set_locals (locals s) t)) ->
 normal P (Call (Some (None,None)) f xs) Q.
Proof.
 intros A B s t C H E.
 exact (proj2 (Invoke.invoke _ _ _ _ _ _ any (A s C H)
   (fun v u K=>B s v u H K) _ _ E)).
Qed.
Lemma called P Q x sh f xs p a b (S:VM->Result) :
 (forall s,proper s -> P s -> target s f xs a (S s)) ->
 (forall s t v, proper s -> P s -> S s v t -> Q (set_var x v (set_locals (locals s) t))) ->
 under Q p b -> under P (DecCall x sh f xs p) (1+a+b).
Proof.
 intros A D B s H I. rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (OPT_MMAP (eval s) xs) as [args|] eqn:L;[|cbn [snd];lia].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:T;[|cbn [snd];lia].
 destruct (clock s=?0);[cbn [snd clock set_locals empty_locals];lia|].
 rewrite fix_clock_evaluate. specialize (A _ H I _ _ _ _ L T).
 pose proof (pay _ _ _ _ _ A) as U.
 destruct (evaluate (q,_)) as [[[| | | |v| | ]|] u] eqn:K;
   cbn [snd clock set_locals empty_locals dec_clock set_clock] in *;try lia.
 destruct (_ && _)%bool;[|cbn [snd clock set_locals];lia].
 specialize (B (set_var x v (set_locals (locals s) u)) (proper_end _ _ _ _ K H)
  (D s u v H I (proj2 (A _ _ K)))).
 unfold set_var in B |- *. destruct (evaluate (p,_)). cbn [snd clock set_locals] in *;lia.
Qed.
Lemma assigned s t x e w : gives s e w -> evaluate (Assign Local x e,s)=(None,t) ->
 t=set_var x (V w) s.
Proof.
 intros A E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 unfold gives in A;rewrite A in E. destruct (is_valid_value _ _ _ _);[|discriminate E].
 injection E as E;subst t;reflexivity.
Qed.
Lemma loop P e p m i :
 motion m i p=Some true ->
 (forall s, P s -> enabled e s -> exists w,has i w s) ->
 (forall s t,proper s->P s->enabled e s->evaluate (p,dec_clock s)=(None,t)->P t) ->
 normal P (While e p) P.
Proof.
 intros M A B s t C H E. remember (clock s) as k eqn:J;revert s J C H E.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s J C H E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|] eqn:L;try discriminate E.
 destruct (negb _) eqn:T;[|injection E as U;subst;assumption].
 destruct (clock s=?0) eqn:Z;[discriminate E|]. rewrite fix_clock_evaluate in E.
 assert (G:enabled e s) by (exists w;auto). destruct (A _ H G) as [v V].
 destruct (evaluate (p,dec_clock s)) as [r u] eqn:F.
 assert (R:Motion.returns r) by (destruct r as [[]|];try discriminate E;exact I).
 pose proof (proj1 (MotionProof.sound _ _ _ _ M v (dec_clock s) r u V F R)) as U. subst r.
 pose proof (evaluate_clock _ _ _ _ F) as D. cbn [clock dec_clock set_clock] in D. apply N.eqb_neq in Z.
 exact (IH (clock u) ltac:(lia) u eq_refl (proper_end _ _ _ _ F C) (B _ _ C H G F) E).
Qed.
Lemma remains p x w s t : motion unitUp x p=Some false -> has x w s -> evaluate (p,s)=(None,t) ->
 has x w t.
Proof. intros M A E;exact (proj2 (MotionProof.sound _ _ _ _ M _ _ _ _ A E I)). Qed.
Lemma fresh x y w s t v : y<>x -> has x w s ->
 has x w (set_var y v (set_locals (locals s) t)).
Proof. intros H W;apply fresh_scope;[assumption|exact W]. Qed.
