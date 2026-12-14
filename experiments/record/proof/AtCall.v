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
From Candidate.Round Require Import Mapped Charge Under Contract Invoke.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (P Q:VM->Prop).
Definition demand P f xs b :=
 forall s,proper s->P s->forall args p loc ret, OPT_MMAP (eval s) xs=Some args ->
 lookup_code installed f args=Some (p,(loc,ret)) ->
 clock (set_locals loc (dec_clock s))<=b+clock (snd (evaluate (p,set_locals loc (dec_clock s)))).
Lemma always P f xs b : callee f b -> demand P f xs b.
Proof.
 intros A s H _ args p loc ret _ L.
 exact (A args p loc ret L (set_locals loc (dec_clock s)) H).
Qed.
Lemma after P Q x sh f xs p a b (S:Result) :
 demand P f xs a -> confirms P f xs (fun v=>exists t,S v t) ->
 (forall s t v, P s -> (exists t,S v t) -> Q (set_var x v (set_locals (locals s) t))) ->
 under Q p b -> under P (DecCall x sh f xs p) (1+a+b).
Proof.
 intros A G D B s H I. rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (OPT_MMAP (eval s) xs) as [args|] eqn:L;[|cbn [snd];lia].
 rewrite (proj1 H). destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:T;[|cbn [snd];lia].
 destruct (clock s=?0);[cbn [snd clock set_locals empty_locals];lia|].
 rewrite fix_clock_evaluate.
 specialize (A _ H I _ _ _ _ L T).
 destruct (evaluate (q,_)) as [[[| | | |v| | ]|] u] eqn:K;
   cbn [snd clock set_locals empty_locals dec_clock set_clock] in *;try lia.
 destruct (_ && _)%bool;[|cbn [snd clock set_locals empty_locals];lia].
 pose proof (proper_end _ _ _ _ K H) as U.
 specialize (B (set_var x v (set_locals (locals s) u)) U
  (D s u v I (G _ H I _ L _ _ _ T _ _ K))).
 unfold set_var in B |- *. destruct (evaluate (p,_)). cbn [snd clock set_locals] in *;lia.
Qed.
Lemma entered P Q x sh f xs p a b (S:Result) :
 (forall s,proper s -> P s -> target s f xs a S) ->
 (forall s t v, P s -> (exists t,S v t) -> Q (set_var x v (set_locals (locals s) t))) ->
 under Q p b -> under P (DecCall x sh f xs p) (1+a+b).
Proof.
 intros H D B. eapply after;[| |exact D|exact B].
 - intros s C I args q loc ret E L.
   rewrite <- (proj1 C) in L. exact (pay _ _ _ _ _ (H s C I args q loc ret E L)).
 - intros s C I args E q loc ret L v t F. rewrite <- (proj1 C) in L.
   exists t;exact (proj2 (H s C I args q loc ret E L _ _ F)).
Qed.
Lemma priced P x sh f xs p a b :
 demand P f xs a -> bound p b -> under P (DecCall x sh f xs p) (1+a+b).
Proof.
 intros A B. eapply (after _ (fun _=>True) _ _ _ _ _ _ _ any);[exact A| | |apply forget;exact B].
 - intros s C I args E q loc ret L v t F;exists t;exact Logic.I.
 - intros;exact Logic.I.
Qed.
Lemma direct P f xs a k : demand P f xs a ->
 (match k with Some (_,Some _)=> False|_=>True end) -> under P (Call k f xs) (1+a).
Proof.
 intros H K s C I. rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (OPT_MMAP (eval s) xs) as [args|] eqn:L;[|cbn [snd];lia].
 rewrite (proj1 C). destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:T;[|cbn [snd];lia].
 destruct (clock s=?0);[cbn [snd clock set_locals empty_locals];lia|].
 rewrite fix_clock_evaluate. specialize (H _ C I _ _ _ _ L T).
 destruct (evaluate (q,_)) as [r u] eqn:G;cbn [snd clock set_locals dec_clock set_clock] in H.
 destruct k as [[rk [handler|]]|]; try contradiction;
 repeat match goal with |- context[match ?z with _ => _ end] => destruct z end;
 cbn [snd clock set_locals set_globals set_clock set_memory set_ffi empty_locals set_var set_global dec_clock]; try rewrite kvar_clock;try lia.
 all: try (progress cbn [snd clock set_locals empty_locals];lia).
Qed.
