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
From Candidate.Round Require Import Mapped Charge WordData Under Contract Invoke Iteration Guards Affine Access HeaderReturn ScratchArena HeapCode HeapRoom HeapFlow HeapTest.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck InputGuard.
Import panLang.
From Candidate.VisitBounds Require Import FrameFields.
Import FrameFields.
Definition relation := World->World->Prop.
Record order (R:relation) := {
 id : forall s:World, R s s;
 compose_worlds : forall t u:World,R t u ->forall s:World,R s t->R s u
}.
Section Protect.
Variable R0:relation.
Hypothesis M0: order R0.
Lemma chain m n v : R0 n v->R0 m n->R0 m v.
Proof. exact (fun A=>compose_worlds _ M0 _ _ A _). Qed.
Definition flow p := forall s r t,proper s->evaluate (p,s)=(r,t)->viable r->R0 (image s) (image t).
Definition safe f := forall (args:list (v 64)) p loc ret,
 lookup_code installed f args=Some (p,(loc,ret)) ->
 forall s v t,proper s->evaluate (p,s)=(Some (panSem.Return v),t)->R0 (image s) (image t).
Lemma panic : safe trapName.
Proof.
 intros args p loc ret L s a t C E;rewrite (trap_lookup _ _ _ _ L) in E;exfalso;exact (trap_no_value _ _ _ E).
Qed.
Lemma compose p q : flow p -> flow q -> flow (Seq p q).
Proof.
 intros A B s r t C E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E;destruct (evaluate (p,s)) as [[v|] u] eqn:F.
 - injection E as H U;subst;exact (A _ _ _ C F R).
 - exact (chain _ _ _ (B _ _ _ (proper_end _ _ _ _ F C) E R) (A _ _ _ C F I)).
Qed.

Lemma repeat e p : flow p -> flow (While e p).
Proof.
 intros A s r t C E R. remember (clock s) as k eqn:J;revert s J C E.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s J C E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try (reject E).
 destruct (negb _);[|injection E as U V;subst;apply (id _ M0)]. destruct (clock s=?0) eqn:B;[reject E|].
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,dec_clock s)) as [z u] eqn:F.
 assert (H:viable z) by (destruct z as [[]|];try exact I;reject E).
 assert (K:R0 (image s) (image u)) by exact (A (dec_clock s) z u C F H).
 pose proof (evaluate_clock _ _ _ _ F) as D. cbn [clock dec_clock set_clock] in D. apply N.eqb_neq in B.
 destruct z as [[]|];try (injection E as T U;subst;exact K);
 exact (chain _ _ _ (IH (clock u) ltac:(lia) u eq_refl (proper_end _ _ _ _ F C) E) K).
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
 exact (chain _ _ _ (B (set_var x a (set_locals (locals s) u)) _ _ (proper_end _ _ _ _ F C) G R)
 (A _ _ _ _ L (set_locals loc (dec_clock s)) _ _ C F)).
Qed.
Lemma choose e p q : flow p -> flow q -> flow (If e p q).
Proof.
 intros A B s r t C E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try (reject E).
 destruct (negb _);[exact (A _ _ _ C E R)|exact (B _ _ _ C E R)].
Qed.
Lemma direct f xs k : admissible k=true -> safe f -> flow (Call k f xs).
Proof.
 intros M A s r t C E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|];[|reject E]. rewrite (proj1 C) in E.
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|reject E].
 destruct (clock s=?0);[reject E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |a|id v| ]|] u] eqn:F;try (reject E).
 - specialize (A _ _ _ _ L (set_locals loc (dec_clock s)) _ _ C F).
   destruct (negb _);[reject E|].
   destruct k as [[[[[] x]|] h]|];try discriminate M;
     try destruct (is_valid_value _ _ _ _);injection E as U V;subst;try contradiction;exact A.
 - destruct k as [[vk [[id' [x p]]|]]|];try (reject E).
   destruct (bool_decide _);[|reject E]. destruct (FLOOKUP _ _);[|reject E].
   destruct (_ && _)%bool;[|reject E]. exfalso;refine (ending p _ _ _ _ E R).
   destruct vk as [[[] i]|];exact M || discriminate M.
Qed.
Definition leaf p := match p with
 | Skip| Assign Local _ _| panLang.Return _| Break|Continue|Raise _ _
 | Primitive _ _ _=>true
 | _=>false end.
Lemma atom p : leaf p=true -> flow p.
Proof.
 destruct p as [| |k x e| | | | | | | | | | | | | | | | | |];try discriminate.
 all: try solve [intros _ s r t C E R;rewrite evaluate_unfold in E;cbn [evaluate_body] in E;
  repeat match type of E with context[match ?z with _=>_ end]=>destruct z end;
  injection E as U V;subst;apply (id _ M0)].
 destruct k;[|discriminate].
 intros _ s r t C E R;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e);try destruct (is_valid_value _ _ _ _);injection E as H U;subst;apply (id _ M0).
Qed.
Fixpoint inspect (fs:list funname) p :=
 match p with
 | Dec _ _ _ q | While _ q => inspect fs q
 | DecCall _ _ f _ q => (marked fs f && inspect fs q)%bool
 | Call k f _ => (admissible k && marked fs f)%bool
 | If _ p q | Seq p q => (inspect fs p && inspect fs q)%bool
 | _ => leaf p end.
Definition valid (fs:list funname) := forall f,marked fs f=true->safe f.
Theorem proof fs : valid fs -> forall p,inspect fs p=true -> flow p.
Proof.
 intros A. fix IH 1.
 intros p H; destruct p as [| | | | | | | | | | | | | | | | | | | |];
 try solve [apply atom;exact H];cbn [inspect] in H;try apply Bool.andb_true_iff in H as [B D].
 - apply local,IH,H.
 - apply compose;apply IH;assumption.
 - apply choose;apply IH;assumption.
 - apply Protect.repeat,IH,H.
 - apply direct;[assumption|apply A;assumption].
 - apply receive;[apply A|apply IH];assumption.
Qed.
Lemma add f fs : safe f -> valid fs -> valid (f::fs).
Proof.
 intros A B g H. cbn [marked List.existsb] in H.
 apply Bool.orb_true_iff in H as [E|E];[apply bool_decide_spec in E;subst;exact A|exact (B _ E)].
Qed.
Definition start := [trapName].
Lemma initial : valid start.
Proof. apply add;[exact panic|]. intros f H;discriminate H. Qed.
Definition clean fs f := match FLOOKUP installed f with
 | Some (_, (p,_))=>inspect fs p
 | _=>false end.
Lemma sound fs f : valid fs -> clean fs f=true -> safe f.
Proof.
 intros V H args p loc ret E s v t C F. unfold clean in H;unfold lookup_code in E.
 destruct (FLOOKUP _ _) as [[ps [q sh]]|];[|discriminate E].
 destruct (_ && _)%bool;[|discriminate E]. injection E as Q T R;subst.
 exact (proof _ V _ H _ _ _ C F I).
Qed.
Fixpoint verify fs extra :=
 match extra with
 | [] =>true | f::l => (clean fs f && verify (f::fs) l)%bool end.
Fixpoint extend fs (extra:list funname) :=
 match extra with []=>fs | f::l=>extend (f::fs) l end.
Lemma checked fs extra : valid fs -> verify fs extra=true -> valid (extend fs extra).
Proof.
 revert fs;induction extra as [|f l IH];intros fs A H;[exact A|].
 cbn [verify] in H. apply Bool.andb_true_iff in H as [U V].
 apply IH;[apply add;[exact (sound _ _ A U)|exact A]|exact V].
Qed.
End Protect.
