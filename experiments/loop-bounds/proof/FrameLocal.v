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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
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
Import FrameCode FrameStore FrameFields FrameRefill FrameChain FrameCall Grade GradeTable.
Implicit Types (l:Level) (k n:N).
Import ChargeGas.
Implicit Types (Q:World->list Pair->Prop).
Import CoreWrites.

Definition sp := strlit "sp".
Definition stack_pop := strlit "stack_pop".
Definition pc_add := strlit "pc_add".
Definition op_stop := strlit "op_stop".
Definition increase := Seq (put ev 0 (Op Add [field ev 0;ref (strlit "n")])) (panLang.Return (lit 0)).
Definition halt_run := Seq (put ev 104 (lit 0)) (Seq (issue pc_add [lit 1]) (panLang.Return (lit 0))).
Definition fewer m a := word_sub (read m a 16) (W 1).
Definition pop_code e := Dec sp One (field ev 16)
 (Seq (If (eq0 (ref sp)) (Raise exception (lit 2)) Skip)
 (Seq (Assign Local sp (Op Sub [ref sp;lit 1]))
 (Seq (put ev 16 (ref sp)) (panLang.Return e)))).
Inductive take m a : option (panSem.result 64) ->World->Prop :=
 | short v : take m a (Some (Exception exception v)) m
 | retrieved v : read m a 16<>W 0->
   take m a (Some (panSem.Return v)) (write m a 16 (fewer m a)).
Lemma code_add : FLOOKUP installed pc_add=Witness.binding guestFn_pc_add.
Proof. vm_cast_no_check (eq_refl (Witness.binding guestFn_pc_add)). Qed.
Lemma code_pop : FLOOKUP installed stack_pop=Witness.binding guestFn_stack_pop.
Proof. vm_cast_no_check (eq_refl (Witness.binding guestFn_stack_pop)). Qed.
Lemma code_stop : FLOOKUP installed op_stop=Witness.binding guestFn_op_stop.
Proof. vm_cast_no_check (eq_refl (Witness.binding guestFn_op_stop)). Qed.
Lemma pc_body s r t a : ptr (image s) ev a->run increase s r t->
 exists y v0,r=Some (panSem.Return v0) /\ image t=write (image s) a 0 y.
Proof.
 intros P A. destruct (next_put s ev 0 _ a _ _ _ P (atom_add _ _ _) A) as (u&x&_&L&_&B).
 destruct (LoopCases.ret _ _ _ _ _ (lit_ok u 0) B) as [-> ->]. exists x,(V (W 0));auto.
Qed.
Lemma pc_paid s vs r t a : ptr (image s) ev a->from s pc_add vs r t ->
 exists y v0,r=Some (panSem.Return v0) /\ image t=write (image s) a 0 y.
Proof.
 intros P (p&loc&ret&A&F&_). unfold lookup_code in A;rewrite code_add in A.
 cbn [Witness.binding guestFn_pc_add] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as U V0 T. subst p loc ret.
 match type of F with run _ ?u _ _ =>
 exact (pc_body u _ _ a P F) end.
Qed.
Lemma stopped s a r t : proper s->ptr (image s) ev a ->run halt_run s r t->
 exists x v,r=Some (panSem.Return v) /\ image t=write (write (image s) a 104 (W 0)) a 0 x.
Proof.
 intros C P E. destruct (LoopCases.seq _ _ _ _ _ (fun z h Y=>proj1 (stored s ev 104 _ a _ z h P (lit_ok s 0) Y)) E)
   as (u&G0&B).
 destruct (stored s ev 104 _ a _ _ _ P (lit_ok s 0) G0) as [_ [L _]].
 pose proof (outcome_ok _ _ _ _ C G0) as U0.
 assert (K:ptr (image u) ev a) by (rewrite L;exact P).
 assert (U:proper u) by exact U0.
 destruct (Unpack.separate _ _ _ _ _ B) as [[D A]|(v&A&R)];
 destruct (Unpack.direct (Some None) pc_add [lit 1] _ _ _ U A) as
 (h&z&(vs&F&G)&Y);destruct (pc_paid _ _ _ _ _ K G) as (x&w&->&X);
 destruct Y as [(v0&_&[Z T])|(S&_)];try contradiction.
 destruct (LoopCases.ret _ _ _ _ _ (lit_ok v 0) R) as [-> ->].
 exists x,(V (W 0));split;[reflexivity|]. subst v. rewrite L in X. exact X.
Qed.

Lemma stop_paid s vs r t a : proper s->ptr (image s) ev a->from s op_stop vs r t ->
 exists x v,r=Some (panSem.Return v) /\ image t=write (write (image s) a 104 (W 0)) a 0 x.
Proof.
 intros C P (p&loc&ret&A&F&_). unfold lookup_code in A;rewrite code_stop in A.
 cbn [Witness.binding guestFn_op_stop] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as U V0 T. subst p loc ret.
 match type of F with run _ ?u _ _ =>
 exact (stopped u a _ _ C P F) end.
Qed.
Lemma pop_effect s r t a e : ptr (image s) ev a->run (pop_code e) s r t->
 take (image s) a r (image t).
Proof.
 intros P E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&V0&_&M&->).
 rewrite (FrameStore.scalar s _ _ a _ P V0) in M.
 set (w:=read (image s) a 16) in *.
 set (s0:=set_var sp (V w) s) in *.
 assert (Y:has sp w s0) by apply WordData.local.
 change (take (image s) a r (image u)).
 destruct (Unpack.separate _ _ _ _ _ M) as [[N H]|(h&H&B)].
 - destruct (equal_case _ _ _ _ _ _ H) as [[_ K]|(x&_&_&K)].
   + destruct (GradeRules.raised _ _ _ _ _ K) as (z&->&->). constructor.
   + destruct (LoopCases.skip _ _ _ K) as [F _]. contradiction.
 - destruct (equal_case _ _ _ _ _ _ H) as [[_ K]|(x&X&Z&K)].
   + destruct (GradeRules.raised _ _ _ _ _ K) as (z&F&_). discriminate F.
   + destruct (LoopCases.skip _ _ _ K) as [_ ->].
     pose proof (var _ _ _ Y) as Y0. unfold gives in Y0,X. rewrite Y0 in X. injection X as <-.
     pose proof (LoopCases.sequence _ _ _ _ _ _ _ (WordData.sub _ _ _ _ _ Y0 (lit_ok s0 1)) B) as R.
     set (s1:=set_var sp (V (word_sub w (W 1))) s0) in *.
     assert (J:has sp (word_sub w (W 1)) s1) by apply WordData.local.
     destruct (FrameStore.saved s1 ev 16 _ a _ _ _ _ P (var _ _ _ J) R) as (s2&L&_&B2).
     destruct (Unpack.leave _ _ _ _ B2) as (v2&_&->&->).
     change (take (image s) a (Some (panSem.Return v2)) (image s2)).
     rewrite L. apply retrieved;assumption.
Qed.
Theorem popped s a vs r t : ptr (image s) ev a->from s stack_pop vs r t ->
 take (image s) a r (image t).
Proof.
 intros P (p&loc&ret&A&F&_). unfold lookup_code in A;rewrite code_pop in A.
 cbn [Witness.binding guestFn_stack_pop] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as U V0 T. subst p loc ret.
 match type of F with run _ ?u _ _ =>
 exact (pop_effect u _ _ a (panLang.Load (Comb [One;One;One;One])
    (Op Add [field ev 8;Panop Mul [ref sp;lit 32]])) P F) end.
Qed.
