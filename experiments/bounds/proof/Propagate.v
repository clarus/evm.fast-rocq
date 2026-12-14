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
From Candidate Require Import Gas Loops Motion ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import InputCopy InputLoop OutputCode.
From Candidate Require Import MotionProof BufferCost DynCost InferPrice PhaseTable ParseCost.
From Candidate Require Import LogicShell KeccakInit.
From Candidate Require Import MainCost PrefixCost ParseBreak.
From Candidate Require Import BeforeMain GenericCall.
From Candidate Require Import OffsetCheck InputGuard.
From Candidate Require Import OffsetCall FixedPass FixedTable.
From Galette.cakeml.semantics Require Import ast.
Import panLang.
From Candidate Require Import FlowCheck ReadLength.
From Candidate Require Import SplitList.
Section ReturnInfo.
Context {F : Type}.
Implicit Types (s u : state 64 F) (p q : prog 64) (Q:v 64 -> Prop) (P:state 64 F -> Prop).
Definition post P p Q := forall s v u, P s -> evaluate (p,s)=(Some (panSem.Return v),u) -> Q v.
Definition below x n s := exists w, has x w s /\ w2n w<=n.
Lemma step P p q Q : @no_value F p ->
 (forall s u, P s -> evaluate (p,s)=(None,u) -> P u) ->
 post P q Q -> post P (Seq p q) Q.
Proof.
 intros A B C s v u H E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [[r|] t] eqn:G.
 - injection E as L U;subst. exfalso;exact (A _ _ _ G).
 - exact (C _ _ _ (B _ _ H G) E).
Qed.
Lemma track x n p q Q : @no_value F p -> motion unitUp x p=Some false ->
 post (below x n) q Q -> post (below x n) (Seq p q) Q.
Proof.
 intros A B C. apply step;[exact A| |exact C].
 intros s u (w&W&L) E. exists w. split;[|assumption].
 exact (proj2 (sound _ _ _ _ B w s _ u W E I)).
Qed.
Lemma dec_info P (R:state 64 F->Prop) x sh e p Q :
 (forall s v, P s -> eval s e=Some v -> R (set_var x v s)) ->
 post R p Q -> post P (Dec x sh e p) Q.
Proof.
 intros A B s v u H E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [z|] eqn:G;[|discriminate E].
 destruct (bool_decide _);[|discriminate E].
 destruct (evaluate (p,_)) as [t m] eqn:K. injection E as L U;subst t.
 exact (B _ _ _ (A s z H G) K).
Qed.
Lemma keep_dec x n y sh e p Q : y<>x ->
 post (below x n) p Q -> post (below x n) (Dec y sh e p) Q.
Proof.
 intros D A. apply (dec_info _ (below x n));[|exact A]. intros s v (w&W&L) _.
 exists w;split;[apply fresh_scope;assumption|assumption].
Qed.
Ltac start_call E s xs :=
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E;
 destruct (OPT_MMAP (eval s) xs) as [args|];[|discriminate E];
 destruct (lookup_code _ _ _) as [[q [loc ret]]|];[|discriminate E];
 destruct (clock s=?0);[discriminate E|];
 rewrite fix_clock_evaluate in E;
 destruct (evaluate (q,_)) as [[[| | | |z| | ]|] m] eqn:G;try discriminate E.
Lemma keep_call x n y sh f xs p Q : y<>x ->
 post (below x n) p Q -> post (below x n) (DecCall y sh f xs p) Q.
Proof.
 intros D A s v u (w&W&L) E. start_call E s xs.
 destruct (_ && _)%bool;[|discriminate E].
 destruct (evaluate (p,_)) as [r t] eqn:T. injection E as J U. subst r.
 eapply A;[|exact T]. exists w;split;[apply fresh_scope;assumption|assumption].
Qed.
Lemma no_call f xs : @no_value F (Call (Some (None,None)) f xs).
Proof. intros s v u E. start_call E s xs. destruct (negb _);discriminate E. Qed.
Lemma no_if e p q : @no_value F p -> @no_value F q -> @no_value F (If e p q).
Proof.
 intros A B s v u E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[z]| | ]|];try discriminate E.
 destruct (negb _);[exact (A _ _ _ E)|exact (B _ _ _ E)].
Qed.
Lemma no_dec x sh e p : @no_value F p -> @no_value F (Dec x sh e p).
Proof.
 intros A s v u E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e);[|discriminate E]. destruct (bool_decide _);[|discriminate E].
 destruct (evaluate (p,_)) as [r t] eqn:G. injection E as R U;subst r. exact (A _ _ _ G).
Qed.
Lemma no_loop e p : @no_value F p -> @no_value F (While e p).
Proof.
 intros A s. remember (clock s) as n eqn:N. revert s N.
 induction n as [n IH] using (well_founded_induction N.lt_wf_0).
 intros s N v u E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[z]| | ]|];try discriminate E.
 destruct (negb _);[|discriminate E].
 destruct (clock s=?0) eqn:Z;[discriminate E|].
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,dec_clock s)) as [t m] eqn:G.
 pose proof (evaluate_clock _ _ _ _ G). cbn [clock dec_clock set_clock] in *.
 apply N.eqb_neq in Z. destruct t as [[]|];try discriminate E;
 try exact (IH (clock m) ltac:(lia) m eq_refl v u E).
 injection E as R U;subst;exact (A _ _ _ G).
Qed.
Ltac terminates_without_return :=
 intros s v u H; rewrite evaluate_unfold in H;cbn [evaluate_body] in H;
 repeat match type of H with context[match ?h with _ => _ end] => destruct h;try discriminate H end.
Lemma no_store a b : @no_value F (Store a b).
Proof. terminates_without_return. Qed.
Lemma no_byte a b : @no_value F (StoreByte a b).
Proof. terminates_without_return. Qed.
Lemma no_assign vk y e : @no_value F (Assign vk y e).
Proof. terminates_without_return. Qed.
Lemma no_skip : @no_value F Skip.
Proof. intros s v u H;rewrite evaluate_unfold in H;discriminate H. Qed.
End ReturnInfo.
Ltac no_result :=
 repeat first [apply chain | apply no_loop | apply no_if | apply no_dec | apply no_call
   | apply no_store | apply no_byte | apply no_assign | apply no_skip].
