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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore.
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
Import WordData FrameStore.

Definition refill := strlit "refill_frame_state_gas".
Definition msg := strlit "msg".
Definition err := strlit "err".
Definition halt := strlit "frame_halt".
Definition empty := strlit "evm_empty".
Definition refund m a := word_add (read m a 64) (read m a 192).
Definition move m a w := write (write (write m a 64 (refund m a)) a 72 w) a 192 (W 0).
Definition halt_at m a x y := write (write (write m a 184 x) a 64 (W 0)) a 160 y.
Definition refill_body :=
 Dec msg One (field ev 112)
 (Seq (put ev 64 (Op Add [field ev 64;field ev 192]))
 (Seq (put ev 72 (panLang.Load One (Op Add [ref msg;lit 48])))
 (Seq (put ev 192 (lit 0)) (panLang.Return (lit 0))))).
Definition halt_body :=
 Seq (put ev 184 (Op Add [field ev 184;field ev 64]))
 (Seq (put ev 64 (lit 0))
 (Seq (put ev 160 (ref err)) (panLang.Return (lit 0)))).
Lemma code_refill : FLOOKUP installed refill=binding guestFn_refill_frame_state_gas.
Proof. vm_cast_no_check (eq_refl (binding guestFn_refill_frame_state_gas)). Qed.
Lemma code_halt : FLOOKUP installed halt=binding guestFn_frame_halt.
Proof. vm_cast_no_check (eq_refl (binding guestFn_frame_halt)). Qed.
Lemma keep s t g a i x : ptr (image s) g a->image t=write (image s) a i x ->ptr (image t) g a.
Proof. intros H E. rewrite E. exact H. Qed.
Lemma refund_eq s a w : ptr (image s) ev a ->
 gives s (Op Add [field ev 64;field ev 192]) w -> w=refund (image s) a.
Proof.
 intros P A. destruct (FrameStore.sum _ _ _ _ A) as (x&y&H&K&E).
 unfold refund. rewrite (known _ _ _ _ _ P (cell_read _ _ _ _ H)),
                       (known _ _ _ _ _ P (cell_read _ _ _ _ K)).
 injection E as E;exact E.
Qed.
Theorem refill_result s a r t : ptr (image s) ev a ->run refill_body s r t ->
 exists w,image t=move (image s) a w.
Proof.
 intros P E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&_&_&A&->).
 set (s0:=set_var msg v s) in *.
 destruct (next_put s0 _ _ _ a _ _ _ P (atom_add _ _ _) A) as (s1&x&X&L1&_&B).
 rewrite (refund_eq _ _ _ (P:ptr (image s0) ev a) X) in L1.
 destruct (next_put s1 _ _ _ a _ _ _ (keep _ _ _ _ _ _ P L1) (atom_load _ _) B)
 as (s2&y&_&L2&_&C).
 assert (K:ptr (image s2) ev a) by (rewrite L2,L1;exact P).
 destruct (saved s2 _ _ _ a _ _ _ _ K (lit_ok s2 0) C) as (s3&L3&_&D).
 destruct (LoopCases.ret _ _ _ _ _ (lit_ok s3 0) D) as [_ ->].
 exists y. change (image s3=move (image s) a y). rewrite L3,L2,L1. reflexivity.
Qed.
Theorem halt_result s a w r t : ptr (image s) ev a->has err w s->run halt_body s r t->
 exists x,image t=halt_at (image s) a x w.
Proof.
 intros P H E. destruct (next_put s _ _ _ a _ _ _ P (atom_add _ _ _) E)
  as (s1&x&_&L1&K1&A).
 destruct (saved s1 _ _ _ a _ _ _ _ (keep _ _ _ _ _ _ P L1) (lit_ok s1 0) A) as (s2&L2&K2&B).
 assert (G:ptr (image s2) ev a) by (rewrite L2,L1;exact P).
 assert (V:has err w s2) by (unfold has;rewrite K2,K1;exact H).
 destruct (saved s2 _ _ _ a _ _ _ _ G (var _ _ _ V) B) as (s3&L3&_&C).
 destruct (LoopCases.ret _ _ _ _ _ (lit_ok s3 0) C) as [_ ->].
 exists x. change (image s3=halt_at (image s) a x w). rewrite L3,L2,L1;reflexivity.
Qed.

Theorem refilled s a t : ptr (image s) ev a->returns s refill [] t ->
 exists w,image t=move (image s) a w.
Proof.
 intros P (v&p&l&ret0&L&E&T). unfold lookup_code in L;rewrite code_refill in L.
 cbn [binding guestFn_refill_frame_state_gas] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as U Y Z;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 exact (refill_result u a _ _ P E) end.
Qed.
Theorem halted s a w t : ptr (image s) ev a->returns s halt [V w] t->
 exists x,image t=halt_at (image s) a x w.
Proof.
 intros P (v&p&l&ret0&L&E&T). unfold lookup_code in L;rewrite code_halt in L.
 cbn [binding guestFn_frame_halt] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as U Y Z;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 exact (halt_result u a w _ _ P eq_refl E) end.
Qed.
