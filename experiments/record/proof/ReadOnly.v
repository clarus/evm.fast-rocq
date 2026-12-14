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
From Candidate.Round Require Import Mapped Iteration.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition fixed s := set_clock 0 (set_locals FEMPTY s).
Definition inert s t := fixed t=fixed s.
Lemma join s t u : inert s t -> inert t u -> inert s u.
Proof. unfold inert;congruence. Qed.
Definition clean p := forall s r t,proper s -> evaluate (p,s)=(r,t) -> inert s t.
Definition pure f := forall (args:list (v 64)) p loc ret,
 lookup_code installed f args=Some (p,(loc,ret)) -> clean p.
Lemma bind f fn : FLOOKUP installed f=binding fn -> clean (routine fn) -> pure f.
Proof.
 destruct fn;try (intros E _ args p loc ret L;unfold lookup_code in L;rewrite E in L;discriminate L).
 intros E H args p loc ret L. unfold lookup_code in L. rewrite E in L.
 unfold binding in L. destruct (_ && _)%bool in L;[|discriminate L].
 injection L as U T V;subst;exact H.
Qed.
Lemma compose p q : clean p -> clean q -> clean (Seq p q).
Proof.
 intros A B s r t C E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [[v|] u] eqn:G.
 - injection E as R T;subst;exact (A _ _ _ C G).
 - exact (join _ _ _ (A _ _ _ C G) (B _ _ _ (proper_end _ _ _ _ G C) E)).
Qed.
Ltac same E := injection E as Z1 Z2;subst;reflexivity.
Lemma loop e p : clean p -> clean (While e p).
Proof.
 intros A s r t C E. remember (clock s) as k eqn:J;revert s J C E.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s J C E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try (same E).
 destruct (negb _);[|same E]. destruct (clock s=?0) eqn:B;[same E|].
 rewrite fix_clock_evaluate in E.
 destruct (evaluate (p,dec_clock s)) as [z u] eqn:F.
 assert (H:inert s u) by exact (A (dec_clock s) z u C F).
 pose proof (evaluate_clock _ _ _ _ F) as D. cbn [clock dec_clock set_clock] in D. apply N.eqb_neq in B.
 destruct z as [[]|];try (injection E as R T;subst;exact H);
 exact (join _ _ _ H (IH (clock u) ltac:(lia) u eq_refl (proper_end _ _ _ _ F C) E)).
Qed.
Lemma local x sh e p : clean p -> clean (Dec x sh e p).
Proof.
 intros A s r t C E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|];[|same E]. destruct (bool_decide _);[|same E].
 destruct (evaluate (p,_)) as [z u] eqn:F. injection E as R T;subst. exact (A (set_var x v s) _ _ C F).
Qed.
Lemma receive x sh f xs p : pure f -> clean p -> clean (DecCall x sh f xs p).
Proof.
 intros A B s r t C E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|];[|same E].
 rewrite (proj1 C) in E. destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|same E].
 destruct (clock s=?0);[same E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [z u] eqn:F.
 assert (H:inert s u) by exact (A _ _ _ _ L (set_locals loc (dec_clock s)) _ _ C F).
 destruct z as [[| | | |v| | ]|];try (injection E as R T;subst;exact H).
 destruct (_ && _)%bool;[|injection E as R T;subst;exact H].
 destruct (evaluate (p,_)) as [y i] eqn:G. injection E as R T;subst.
 exact (join _ _ _ H (B (set_var x v (set_locals (locals s) u)) _ _ (proper_end _ _ _ _ F C) G)).
Qed.
Lemma notify f xs : pure f -> clean (Call (Some (None,None)) f xs).
Proof.
 intros A s r t C E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|];[|same E].
 rewrite (proj1 C) in E. destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|same E].
 destruct (clock s=?0);[same E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [z u] eqn:F.
 assert (H:inert s u) by exact (A _ _ _ _ L (set_locals loc (dec_clock s)) _ _ C F).
 destruct z as [[| | | |v| | ]|];try (injection E as R T;subst;exact H).
 destruct (negb _);injection E as R T;subst;exact H.
Qed.
Lemma branch e p q : clean p -> clean q -> clean (If e p q).
Proof.
 intros A B s r t C E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try (same E).
 destruct (negb _);[exact (A _ _ _ C E)|exact (B _ _ _ C E)].
Qed.
Definition leaf p := match p with
 | Skip| Assign Local _ _| panLang.Return _| Break|Continue|Raise _ _=>true
 | _=>false end.
Lemma atom p : leaf p=true -> clean p.
Proof.
 destruct p;try discriminate;try (destruct v;[|discriminate]);
 intros _ s r t C E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E;
 repeat match type of E with context[match ?z with _=>_ end]=>destruct z end; same E.
Qed.
Ltac inspect use :=
 first [apply atom;reflexivity|
 lazymatch goal with
 | |- clean (Seq _ _) => apply compose;inspect use
 | |- clean (Dec _ _ _ _) => apply local;inspect use
 | |- clean (If _ _ _) => apply branch;inspect use
 | |- clean (While _ _) => apply loop;inspect use
 | |- clean (Call _ _ _) => apply notify;use
 | |- clean (DecCall _ _ _ _ _) => apply receive;[use|inspect use]
 end].
