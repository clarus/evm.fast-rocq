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
From Candidate.Round Require Import Mapped Charge WordData Under Contract Invoke Iteration Guards Affine Access HeaderReturn ScratchArena HeapCode HeapRoom.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck InputGuard.
Import panLang.
Definition viable (r:option (result 64)) := match r with
 | None|Some panSem.Break|Some panSem.Continue|Some (panSem.Return _) =>True
 | _=>False end.
Definition flow p := forall s r t,proper s->evaluate (p,s)=(r,t)->viable r->room t<=room s.
Definition safe f := forall (args:list (v 64)) p loc ret,
 lookup_code installed f args=Some (p,(loc,ret)) ->
 forall s v t,proper s->evaluate (p,s)=(Some (panSem.Return v),t)->room t<=room s.
Definition stops p := forall s r t,evaluate (p,s)=(r,t)->viable r->False.
Lemma allocator : safe HeapRoom.name.
Proof. intros args p loc ret L s a t C E;exact (returned _ _ _ _ _ _ _ L C E). Qed.
Lemma panic : safe trapName.
Proof.
 intros args p loc ret L s a t C E;rewrite (trap_lookup _ _ _ _ L) in E;exfalso;exact (trap_no_value _ _ _ E).
Qed.
Lemma compose p q : flow p -> flow q -> flow (Seq p q).
Proof.
 intros A B s r t C E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E;destruct (evaluate (p,s)) as [[v|] u] eqn:F.
 - injection E as H U;subst;exact (A _ _ _ C F R).
 - exact (N.le_trans _ _ _ (B _ _ _ (proper_end _ _ _ _ F C) E R) (A _ _ _ C F I)).
Qed.
Ltac reject E := injection E as U1 U2;subst;contradiction.
Lemma repeat e p : flow p -> flow (While e p).
Proof.
 intros A s r t C E R. remember (clock s) as k eqn:J;revert s J C E.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s J C E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try (reject E).
 destruct (negb _);[|injection E as U V;subst;reflexivity]. destruct (clock s=?0) eqn:B;[reject E|].
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,dec_clock s)) as [z u] eqn:F.
 assert (H:viable z) by (destruct z as [[]|];try exact I;reject E).
 assert (K:room u<=room s) by exact (A (dec_clock s) z u C F H).
 pose proof (evaluate_clock _ _ _ _ F) as D. cbn [clock dec_clock set_clock] in D. apply N.eqb_neq in B.
 destruct z as [[]|];try (injection E as T U;subst;exact K);
 exact (N.le_trans _ _ _ (IH (clock u) ltac:(lia) u eq_refl (proper_end _ _ _ _ F C) E) K).
Qed.
Lemma local x sh e p : flow p -> flow (Dec x sh e p).
Proof.
 intros A s r t C E R;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|];[|reject E]. destruct (bool_decide _);[|reject E].
 destruct (evaluate (p,_)) as [z u] eqn:F. injection E as L T;subst. exact (A (set_var x v s) _ _ C F R).
Qed.
Lemma receive x sh f xs p : safe f -> flow p -> flow (DecCall x sh f xs p).
Proof.
 intros A B s r t C E R;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|];[|reject E]. rewrite (proj1 C) in E.
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|reject E].
 destruct (clock s=?0);[reject E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |a| | ]|] u] eqn:F;try (reject E).
 destruct (_ && _)%bool;[|reject E]. destruct (evaluate (p,_)) as [y i] eqn:G.
 injection E as H T;subst r t.
 exact (N.le_trans _ _ _ (B (set_var x a (set_locals (locals s) u)) _ _ (proper_end _ _ _ _ F C) G R)
 (A _ _ _ _ L (set_locals loc (dec_clock s)) _ _ C F)).
Qed.
Lemma choose e p q : flow p -> flow q -> flow (If e p q).
Proof.
 intros A B s r t C E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try (reject E).
 destruct (negb _);[exact (A _ _ _ C E R)|exact (B _ _ _ C E R)].
Qed.
Lemma raise id e : stops (Raise id e).
Proof.
 intros s r t E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (FLOOKUP _ _),(eval s e);try (reject E). destruct (_ && _)%bool;reject E.
Qed.
Lemma insist f xs p : stops p -> stops (Seq (Call (Some (None,None)) f xs) p).
Proof.
 intros A s r t E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (Call _ _ _,_)) as [[v|] u] eqn:G;
 [|exact (A _ _ _ E R)]. injection E as H T;subst r t.
 rewrite evaluate_unfold in G;cbn [evaluate_body] in G.
 destruct (OPT_MMAP _ _);[|reject G]. destruct (lookup_code _ _ _) as [[q [loc ret]]|];[|reject G].
 destruct (clock s=?0);[reject G|]. rewrite fix_clock_evaluate in G.
 destruct (evaluate (q,_)) as [[[| | | |a| | ]|] u'] eqn:F;try (reject G).
 destruct (negb _);[reject G|discriminate G].
Qed.
