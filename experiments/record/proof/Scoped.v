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
From Candidate.Round Require Import Mapped Charge Meter MeterCall FiniteWalk Quiet.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Implicit Types (P Q:VM->Prop).
Definition scoped P p b := forall s r t,proper s -> P s ->
 evaluate (p,s)=(r,t) -> r<>Some panSem.TimeOut -> clock s<=b+clock t.
Lemma weaken P p b : Meter.finite p b -> scoped P p b.
Proof.
 intros A s r t C _ E R. specialize (A _ _ _ C E R). unfold none in A;lia.
Qed.
Lemma no_test P p b : (forall s,proper s->P s) -> scoped P p b -> Meter.finite p b.
Proof.
 intros D A s r t C E R. specialize (A _ _ _ C (D s C) E R);lia.
Qed.
Lemma seq P Q p q a b : scoped P p a ->
 (forall s t,proper s->P s->evaluate (p,s)=(None,t)->Q t) ->
 scoped Q q b -> scoped P (Seq p q) (a+b).
Proof.
 intros A D B s r t C I E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E.
 destruct (evaluate (p,s)) as [[z|] u] eqn:G.
 - injection E as Z U;subst. specialize (A _ _ _ C I G R);lia.
 - specialize (A _ _ _ C I G ltac:(discriminate)).
   specialize (B _ _ _ (proper_end _ _ _ _ G C) (D _ _ C I G) E R);lia.
Qed.
Lemma dec P Q x sh e p b :
 (forall s v,P s -> eval s e=Some v -> Q (set_var x v s)) ->
 scoped Q p b -> scoped P (Dec x sh e p) b.
Proof.
 intros D A s r t C I E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|] eqn:H;[|injection E as U V;subst;lia].
 destruct (bool_decide _);[|injection E as U V;subst;lia].
 destruct (evaluate (p,_)) as [z u] eqn:G. injection E as L U;subst r t.
 exact (A (set_var x v s) _ _ C (D s v I H) G R).
Qed.
Lemma branch P e p q a b : scoped P p a -> scoped P q b -> scoped P (If e p q) (N.max a b).
Proof.
 intros A B s r t C I E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[z]| | ]|];try (injection E as U V;subst;lia).
 destruct (negb _);[specialize (A _ _ _ C I E R)|specialize (B _ _ _ C I E R)];lia.
Qed.
Lemma after P Q f b x sh xs q c : child blank f b ->
 (forall s v t, P s -> Q (later s x v t)) -> scoped Q q c ->
 scoped P (DecCall x sh f xs q) (1+b+c).
Proof.
 intros A D B s r t C I E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|];[|injection E as U V;subst;lia].
 destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:L;[|injection E as U V;subst;lia].
 destruct (clock s=?0);[injection E as U V;subst;contradiction|].
 rewrite fix_clock_evaluate in E. fold (entry s loc) in E.
 destruct (evaluate (p,entry s loc)) as [z u] eqn:G.
 assert (K:z<>Some panSem.TimeOut) by (intro H;subst z;injection E as Y V;subst;contradiction).
 pose proof (MeterCall.lookup _ _ _ _ _ _ _ _ _ _ A C L G K) as T.
 change (clock s<=1+b+0+clock u) in T.
 destruct z as [[| | | |v| | ]|];try (injection E as U V;subst;cbn [clock empty_locals set_locals];lia).
 destruct (_ && _)%bool;[|injection E as U V;subst;lia].
 fold (later s x v u) in E.
 destruct (evaluate (q,later s x v u)) as [z h] eqn:J. injection E as U V;subst r t.
 specialize (B (later s x v u) _ _ (proper_end _ _ _ _ G C) (D _ _ _ I) J R).
 change (clock u<=c+clock h) in B.
 cbn [clock set_locals];lia.
Qed.
Theorem loop P Q e p (R:VM->N) n b :
 (forall s,proper s->P s-> Q s /\ R s<=n) ->
 (forall s,proper s->Q s->enabled e s->done e p s->0<R s /\
   forall t,turn e p s t -> done e p t -> Q t /\ R t<R s) ->
 Meter.finite p b -> scoped P (While e p) (n*(1+b)).
Proof.
 intros J H B s r t U V E K.
 destruct (J s U V) as [X L].
 apply (N.le_trans _ (R s*(1+b)+clock t));[|nia]. clear V L.
 remember (clock s) as k eqn:A. revert s A U X E.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s A U X E. assert (D:done e p s) by (unfold done;rewrite E;exact K).
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|] eqn:F;try (injection E as _ M;subst t;lia).
 destruct (negb _) eqn:T; [|injection E as _ M;subst t;lia].
 destruct (clock s =? 0) eqn:Z; [injection E as Y _;subst r;contradiction|].
 assert (G:enabled e s) by (exists w;auto). destruct (H s U X G D) as [Y W].
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,dec_clock s)) as [z u] eqn:M.
 pose proof (evaluate_clock _ _ _ _ M) as O. cbn [clock dec_clock set_clock] in O.
 apply N.eqb_neq in Z.
 assert (N: z<>Some panSem.TimeOut) by (intros Q';subst z;injection E as F' _;subst;contradiction).
 specialize (B (dec_clock s) _ _ U M N). unfold none in B;cbn [clock dec_clock set_clock] in B.
 destruct z as [res|]; [destruct res|];try (injection E as _ C;subst t;nia);
 assert (DU:done e p u) by (unfold done;rewrite E;exact K);
 destruct (W u (conj G (ex_intro _ _ (conj M I))) DU) as [F' L];
 specialize (IH (clock u) ltac:(lia) u eq_refl (proper_end _ _ _ _ M U) F' E);nia.
Qed.
