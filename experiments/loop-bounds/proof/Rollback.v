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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances HeapFlow Protected JournalStore MoreCode.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund NoReturn JournalUndo JournalEntry.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
From Galette.HOL.src.combin Require Import combin.
Import WordData.
Import FrameStore.
Import FrameRefill.
Import FrameException.
Import FrameChain.
Implicit Types (f g:Pair) (fs gs:list Pair).
Import FrameCongruence.
Import FrameCode FrameStore FrameFields FrameRefill FrameChain FrameCall.
Import JournalUndo.
Import JournalEntry.

Definition normal p := forall s r t,evaluate (p,s)=(r,t)->viable r->r=None.
Lemma regular (f0:funname) args : normal (issue f0 args).
Proof.
 intros s r t E V0. unfold issue in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _);[|injection E as U T;subst;contradiction].
 destruct (lookup_code _ _ _) as [[p [loc ret]]|];[|injection E as U T;subst;contradiction].
 destruct (clock s=?0);[injection E as U T;subst;contradiction|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (p,_)) as [[[| | | |v| | ]|] u];try (injection E as U T;subst;contradiction).
 destruct (negb _);injection E as U T;subst;[contradiction|reflexivity].
Qed.
Lemma choose e p q : normal p->normal q->normal (If e p q).
Proof.
 intros H K s r t E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try (injection E as U T;subst;contradiction).
 destruct (negb _);[eapply H|eapply K];eassumption.
Qed.
Lemma dec k sh e p : normal p->normal (Dec k sh e p).
Proof.
 intros H s r t E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e);[|injection E as U T;subst;contradiction].
 destruct (bool_decide _);[|injection E as U T;subst;contradiction].
 destruct (evaluate (p,_)) as [z u] eqn:J. injection E as U T;subst;exact (H _ _ _ J R).
Qed.
Lemma assign k e p : normal p->normal (Seq (Assign Global k e) p).
Proof.
 intros H s r t E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e);[|injection E as U T;subst;contradiction].
 destruct (is_valid_value _ _ _ _);[eapply H;eassumption|injection E as U T;subst;contradiction].
Qed.
Lemma simple : normal undo.
Proof. apply assign. do 3 apply dec. apply choose;apply regular. Qed.

Inductive operations : World->World->Prop :=
| done m : operations m m
| next m m1 m2 : heads m m1->JournalEntry.single m m1->operations m1 m2->operations m m2.
Lemma rolled s r t : proper s->evaluate (rollback,s)=(r,t)->viable r->
 r=None /\ operations (image s) (image t).
Proof.
 intros P E R. remember (clock s) as k eqn:J. revert s J P E.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s J P E. unfold rollback in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s cond) as [[[w]| | ]|] eqn:W0;try (injection E as U T;subst;contradiction).
 destruct (negb _) eqn:T;[|injection E as U Y;subst;split;constructor].
 destruct (clock s=?0) eqn:Z;[injection E as U Y;subst;contradiction|].
 rewrite fix_clock_evaluate in E. destruct (evaluate (undo,dec_clock s)) as [z u] eqn:G.
 assert (Q:viable z) by (destruct z as [[]|];try exact Logic.I;injection E as U Y;subst;contradiction).
 pose proof (simple _ _ _ G Q) as ->.
 assert (D:clock u<k).
 { pose proof (evaluate_clock _ _ _ _ G). cbn [dec_clock clock set_clock] in *;apply N.eqb_neq in Z;lia. }
 destruct (IH _ D u eq_refl (proper_end _ _ _ _ G P) E) as [A B].
 split;[exact A|]. eapply next;[| |exact B].
 - exact (no_change (dec_clock s) _ P (conj G Completion.normal)).
 - apply (exactly s u P);[exists w;auto|exact (conj G Completion.normal)].
Qed.

Lemma returned s t v : proper s->run JournalUndo.body s (Some (panSem.Return v)) t ->
 operations (image s) (image t).
Proof.
 intros P A. destruct (Unpack.separate _ _ _ _ _ A) as [[_ H]|(u&H&G)].
 - destruct (rolled _ _ _ P (proj1 H) Logic.I) as [B _]. discriminate B.
 - destruct (rolled _ _ _ P (proj1 H) Logic.I) as [_ B].
   destruct (LoopCases.ret _ _ _ _ _ (lit_ok u 0) G) as [_ ->];exact B.
Qed.
Lemma restore_state s t vs : proper s->returns s state_undo vs t->operations (image s) (image t).
Proof.
 intros P (v&p&l&ret0&L&E&T). unfold lookup_code in L;unfold state_undo in L;rewrite code_state_restore in L.
 cbn [binding guestFn_state_restore] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as U Y Z;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 exact (returned u _ _ P E) end.
Qed.
Lemma finish_body s t v : proper s->run epi_code s (Some (panSem.Return v)) t ->
 operations (image s) (image t).
Proof.
 intros P A. destruct (NoReturn.last (If (nz (field ev 160)) (issue state_undo [field cc 24]) Skip) _ _ _ _ eq_refl A) as (u&B&C).
 destruct (LoopCases.ret _ _ _ _ _ (lit_ok u 0) C) as [_ ->].
 destruct (FrameFields.fork _ _ _ _ _ _ B) as (w&_&U);destruct (negb _).
 - destruct (FrameCall.regular _ _ _ _ P U) as (vs&u1&_&H&->).
   exact (restore_state _ _ _ P H).
 - destruct (LoopCases.skip _ _ _ U) as [_ ->];constructor.
Qed.
Theorem result s t : proper s->returns s epi [] t->operations (image s) (image t).
Proof.
 intros P (v&p&l&ret0&L&E&T). unfold lookup_code in L;rewrite JournalUndo.code in L.
 cbn [binding guestFn_frame_epilogue] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as U Y Z;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 exact (finish_body u _ _ P E) end.
Qed.
