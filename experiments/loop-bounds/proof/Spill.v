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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Triple.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir.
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
Implicit Types (Q:World->list Pair->Prop) (i j:N) (e:exp 64) (key:varname).
Import Saturating.
Import Reservoir.

Definition add_at a i x m :=write m a i (word_add (read m a i) x).
Definition move_to_spill m a x :=
 write (write (write m a 72 (W 0)) a 64 (word_sub (read m a 64) x)) a 192 (word_add (read m a 192) x).
Definition unspill m a x y :=
 write (write (add_at a 64 x m) a 192 (word_sub (read m a 192) x)) a 72 y.
Lemma addition s a i key w e x : ptr (image s) ev a->has key w s->
 e=Op Add [FrameCode.field ev i;ref key]->gives s e x->
 x=word_add (read (image s) a i) w.
Proof.
 intros P A -> Y. destruct (FrameStore.sum _ _ _ _ Y) as (u&v&H&G&K).
 pose proof (FrameStore.scalar s _ _ a _ P H) as R.
 change (eval s (ref key)=Some (V w)) in A. unfold gives in G;rewrite A in G.
 injection G as <-;injection R as ->;injection K as ->;reflexivity.
Qed.
Lemma transfer s a x r t :ptr (image s) ev a->has gl (read (image s) a 64) s->has rem x s->
 run (Seq (put ev 72 (lit 0)) (Seq (put ev 64 (Op Sub [ref gl;ref rem]))
 (Seq (put ev 192 (Op Add [FrameCode.field ev 192;ref rem])) success))) s r t->
 r=Reservoir.ok /\ image t=move_to_spill (image s) a x.
Proof.
 intros P A X E.
 destruct (FrameStore.saved _ _ _ _ _ _ _ _ _ P (lit_ok s 0) E) as (u&L1&K1&B1).
 pose proof (CellVars.read_set s u _ _ A K1) as U.
 pose proof (CellVars.read_set s u _ _ X K1) as V0.
 assert (P1:ptr (image u) ev a) by (rewrite L1;exact P).
 destruct (FrameStore.saved _ _ _ _ _ _ _ _ _ P1
 (WordData.sub _ _ _ _ _ (var _ _ _ U) (var _ _ _ V0)) B1) as (h&L2&K2&B2).
 assert (P2:ptr (image h) ev a) by (rewrite L2;exact P1).
 destruct (FrameStore.next_put _ _ _ _ _ _ _ _ P2 (atom_add _ _ _) B2) as (g&z&Z&L3&_&B3).
 pose proof (addition h a 192 rem x _ z P2 (CellVars.read_set u h _ _ V0 K2) eq_refl Z) as R;subst z.
 destruct (LoopCases.ret _ _ _ _ _ (lit_ok g 0) B3) as [-> ->].
 split;[reflexivity|]. change (image g=move_to_spill (image s) a x).
 rewrite L3,L2,L1,!elsewhere by lia. reflexivity.
Qed.
Lemma applied s a w x r t :ptr (image s) ev a->has gl (read (image s) a 64) s->
 has sg w s->has amount x s->run use s r t->
 r=Reservoir.ok /\ image t=move_to_spill (image s) a (word_sub x w).
Proof.
 intros P A B K E.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (WordData.sub _ _ _ _ _ (var _ _ _ K) (var _ _ _ B)) E) as (u&G&->).
 exact (transfer (set_var rem (V (word_sub x w)) s) a _ _ _ P
   (FrameFields.other s rem gl _ _ ltac:(discriminate) A) (WordData.local _ _ _) G).
Qed.
Lemma refunded s a w x r t :ptr (image s) ev a->has spill (read (image s) a 192) s->
 has from_gl x s->has amount w s->run shift s r t->
 r=Reservoir.ok /\ exists y,image t=unspill (image s) a x y.
Proof.
 intros P A X W0 E.
 destruct (FrameStore.next_put _ _ _ _ _ _ _ _ P (atom_add _ _ _) E) as (u&z&Z&L1&K1&B1).
 pose proof (addition s a 64 from_gl x _ z P X eq_refl Z) as R;subst z.
 pose proof (CellVars.read_set s u _ _ A K1) as U. pose proof (CellVars.read_set s u _ _ X K1) as V0.
 assert (P1:ptr (image u) ev a) by (rewrite L1;exact P).
 destruct (FrameStore.saved _ _ _ _ _ _ _ _ _ P1
 (WordData.sub _ _ _ _ _ (var _ _ _ U) (var _ _ _ V0)) B1) as (h&L2&K2&B2).
 assert (P2:ptr (image h) ev a) by (rewrite L2;exact P1).
 destruct (FrameStore.next_put _ _ _ _ _ _ _ _ P2 (atom_add _ _ _) B2) as (g&y&_&L3&_&B3).
 destruct (LoopCases.ret _ _ _ _ _ (lit_ok g 0) B3) as [-> ->].
 split;[reflexivity|]. exists y;change (image g=unspill (image s) a x y).
 rewrite L3,L2,L1. reflexivity.
Qed.
