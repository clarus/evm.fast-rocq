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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable.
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

Definition amount := strlit "amount".
Definition gl := strlit "gl".
Definition too_low := Cmp Lower (ref gl) (ref amount).
Definition reject_low := If too_low (Raise exception (lit 4)) Skip.
Definition debit := put ev 64 (Op Sub [ref gl;ref amount]).
Definition record_used := put ev 184 (Op Add [field ev 184;ref amount]).
Definition program := Dec gl One (field ev 64)
 (Seq reject_low (Seq debit (Seq record_used (panLang.Return (lit 0))))).
Definition charged m a x y := write (write m a 64 (word_sub (read m a 64) x)) a 184 y.
Inductive payment m a x : option (panSem.result 64) -> World -> Prop :=
| no_gas v : w2n (read m a 64)<w2n x->payment m a x (Some (Exception exception v)) m
| okay v y : w2n x<=w2n (read m a 64)->payment m a x (Some (panSem.Return v)) (charged m a x y).
Lemma code : FLOOKUP installed charge=Witness.binding guestFn_charge_gas.
Proof. vm_cast_no_check (eq_refl (Witness.binding guestFn_charge_gas)). Qed.
Lemma funds s w x : has gl w s->has amount x s->Contract.test s too_low (w2n w<?w2n x).
Proof.
 intros A B. pose proof (WordData.compare s Lower _ _ _ _ (var _ _ _ A) (var _ _ _ B)) as E.
 cbn [word_cmp] in E. rewrite word_lo_w2n in E. exact E.
Qed.
Lemma raised s e q r t : run (Seq (Raise exception e) q) s r t ->
 exists v,r=Some (Exception exception v) /\ image t=image s.
Proof.
 intros E. destruct (Unpack.separate _ _ _ _ _ E) as [[_ H]|(u&H&_)];
 destruct (GradeRules.raised _ _ _ _ _ H) as (v&Y&T);
 [subst;exists v;auto|discriminate Y].
Qed.
Theorem body_paid s a x r t : ptr (image s) ev a->has amount x s ->run program s r t->
 payment (image s) a x r (image t).
Proof.
 intros P A E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&V0&_&M&->).
 rewrite (FrameStore.scalar s _ _ a _ P V0) in M.
 set (w:=read (image s) a 64) in *.
 set (s0:=set_var gl (V w) s) in *.
 assert (Y:has gl w s0) by apply WordData.local.
 assert (X:has amount x s0) by (apply other;[discriminate|exact A]).
 pose proof (funds _ _ _ Y X) as T.
 change (payment (image s) a x r (image u)).
 destruct (Unpack.separate _ _ _ _ _ M) as [[N H]|(h&H&B)].
 - pose proof (Unpack.choice _ _ _ _ _ _ _ T H) as K. destruct (w2n w<?w2n x) eqn:Q.
   + destruct (GradeRules.raised _ _ _ _ _ K) as (z&->&->). apply no_gas;apply N.ltb_lt,Q.
   + destruct (LoopCases.skip _ _ _ K) as [F _]. contradiction.
 - pose proof (Unpack.choice _ _ _ _ _ _ _ T H) as K. destruct (w2n w<?w2n x) eqn:Q.
   + destruct (GradeRules.raised _ _ _ _ _ K) as (z&F&_). discriminate F.
   + destruct (LoopCases.skip _ _ _ K) as [_ ->].
     destruct (FrameStore.saved s0 ev 64 _ a _ _ _ _ P
        (WordData.sub _ _ _ _ _ (var _ _ _ Y) (var _ _ _ X)) B) as (s1&L1&_&B1).
     assert (J:ptr (image s1) ev a) by (rewrite L1;exact P).
     destruct (next_put s1 ev 184 _ a _ _ _ J (atom_add _ _ _) B1) as (s2&y&_&L2&_&B2).
     destruct (LoopCases.ret _ _ _ _ _ (lit_ok s2 0) B2) as [-> ->].
     change (payment (image s) a x (Some (panSem.Return (V (W 0)))) (image s2)). rewrite L2,L1. apply okay;apply N.ltb_ge,Q.
Qed.
Theorem effect s a x r t : ptr (image s) ev a->from s charge [V x] r t ->
 payment (image s) a x r (image t).
Proof.
 intros P (p&loc&ret&A&F&_). unfold lookup_code in A;rewrite code in A.
 cbn [Witness.binding guestFn_charge_gas] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as U V0 T. subst p loc ret.
 match type of F with run _ ?u _ _ =>
 exact (body_paid u a x _ _ P eq_refl F) end.
Qed.
