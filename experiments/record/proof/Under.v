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
From Candidate.Round Require Import Mapped Charge Progress.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FlowCheck.
Definition Inv := state 64 HostMemory -> Prop.
Implicit Types (P Q:Inv).
Definition under P p b :=
 forall s, proper s -> P s -> clock s <= b + clock (snd (evaluate (p,s))).
Definition confirms P f xs (post: v 64 -> Prop) :=
 forall s, proper s -> P s -> forall args, OPT_MMAP (eval s) xs=Some args ->
 forall p loc ret, lookup_code installed f args=Some (p,(loc,ret)) ->
 forall v u, evaluate (p,set_locals loc (dec_clock s))=(Some (panSem.Return v),u) -> post v.
Lemma forget P p b : bound p b -> under P p b.
Proof. intros H s G _;apply H,G. Qed.
Lemma start p b : under (fun _=>True) p b -> bound p b.
Proof. intros H s G;exact (H s G I). Qed.
Lemma then_under P Q p q a b : bound p a ->
 (forall s t, proper s -> P s -> evaluate (p,s)=(None,t) -> Q t) ->
 under Q q b -> under P (Seq p q) (a+b).
Proof.
 intros A T B s H C. specialize (A _ H).
 rewrite evaluate_unfold;cbn [evaluate_body]. rewrite fix_clock_evaluate.
 destruct (evaluate (p,s)) as [[v|] t] eqn:E;cbn [snd] in *;[lia|].
 specialize (B t (proper_end _ _ _ _ E H) (T _ _ H C E));lia.
Qed.
Lemma define_under P Q x sh e p b :
 (forall s v,P s -> eval s e=Some v -> Q (set_var x v s)) ->
 under Q p b -> under P (Dec x sh e p) b.
Proof.
 intros D A s C I. rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (eval s e) as [v|] eqn:E;[|cbn [snd];lia].
 destruct (bool_decide _);[|cbn [snd];lia].
 specialize (A (set_var x v s) C (D s v I E)). unfold set_var in A |- *.
 destruct (evaluate (p,_)); exact A.
Qed.
Lemma call_under P Q x sh f xs p a b post :
 callee f a -> confirms P f xs post ->
 (forall s t v, P s -> post v -> Q (set_var x v (set_locals (locals s) t))) ->
 under Q p b -> under P (DecCall x sh f xs p) (1+a+b).
Proof.
 intros A G D B s H I. rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (OPT_MMAP (eval s) xs) as [args|] eqn:L;[|cbn [snd];lia].
 rewrite (proj1 H). destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:T;[|cbn [snd];lia].
 destruct (clock s=?0);[cbn [snd clock set_locals empty_locals];lia|].
 rewrite fix_clock_evaluate.
 specialize (A _ _ _ _ T (set_locals loc (dec_clock s)) H).
 destruct (evaluate (q,_)) as [[[| | | |v| | ]|] u] eqn:K;
   cbn [snd clock set_locals empty_locals dec_clock set_clock] in *;try lia.
 destruct (_ && _)%bool;[|cbn [snd clock set_locals empty_locals];lia].
 pose proof (proper_end _ _ _ _ K H) as U.
 specialize (B (set_var x v (set_locals (locals s) u)) U
  (D s u v I (G _ H I _ L _ _ _ T _ _ K))).
 unfold set_var in B |- *. destruct (evaluate (p,_)). cbn [snd clock set_locals] in *;lia.
Qed.
Lemma scope_under P x sh f xs p a b :
 callee f a -> (forall s t v, P s -> P (set_var x v (set_locals (locals s) t))) ->
 under P p b -> under P (DecCall x sh f xs p) (1+a+b).
Proof.
 intros A D H. eapply (call_under _ _ _ _ _ _ _ _ _ (fun _=>True));
 [exact A|intros ? ? ? ? ? ? ? ? ? ? ? ?;exact I|intros;apply D;assumption|exact H].
Qed.
Lemma rank_under P e p (R:state 64 HostMemory->N) n b :
 (forall s, P s -> R s<=n) ->
 (forall s, P s -> enabled e s -> 0<R s) ->
 (forall s r t,P s -> enabled e s -> evaluate (p,dec_clock s)=(r,t) -> stays r ->
  P t /\ R t<R s) -> bound p b -> under P (While e p) (n*(1+b)).
Proof.
 intros M A D B s H I.
 assert (L : pays e p (fun t=>proper t /\ P t) (fun u=>R u*(1+b))).
 { intros t [T U] G r u E. specialize (A _ U G).
   specialize (B (dec_clock t) T);rewrite E in B;cbn [snd clock dec_clock set_clock] in B.
   split;[nia|]. intro K. destruct (D _ _ _ U G E K).
   split;[split;[exact (proper_end _ _ _ _ E T)|assumption]|nia]. }
 eapply N.le_trans;[exact (loop_budget _ _ _ _ L _ (conj H I))|].
 apply N.add_le_mono_r,N.mul_le_mono_r,M,I.
Qed.
