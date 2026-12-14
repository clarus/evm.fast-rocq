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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove.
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
Import Spill.
Import StateGas CoreWrites.
Lemma code_incorporate_child_on_error : FLOOKUP installed (strlit "incorporate_child_on_error")=Witness.binding guestFn_incorporate_child_on_error.
Proof. exact (eq_refl (Witness.binding guestFn_incorporate_child_on_error) <: FLOOKUP installed (strlit "incorporate_child_on_error")=Witness.binding guestFn_incorporate_child_on_error). Qed.
Lemma code_incorporate_child_on_success : FLOOKUP installed (strlit "incorporate_child_on_success")=Witness.binding guestFn_incorporate_child_on_success.
Proof. exact (eq_refl (Witness.binding guestFn_incorporate_child_on_success) <: FLOOKUP installed (strlit "incorporate_child_on_success")=Witness.binding guestFn_incorporate_child_on_success). Qed.
Definition child := strlit "child".
Definition back := strlit "incorporate_child_on_error".
Definition receive := strlit "incorporate_child_on_success".
Definition at_key key i : exp 64 := panLang.Load One (Op Add [ref key;lit i]).
Definition read_child i := at_key child i.
Definition move_cell i := FrameStore.put ev i (Op Add [FrameCode.field ev i;read_child i]).
Definition accumulate m a b i :=add_at a i (read m b i) m.
Definition failed m a b :=accumulate (accumulate (accumulate m a b 64) a b 72) a b 184.
Definition succeeded m a b :=accumulate (failed m a b) a b 192.
Definition share := Seq (move_cell 64) (Seq (move_cell 72) (Seq (move_cell 184) success)).
Definition invoke1 name arg := syntax (Some None) name [arg].
Definition rep := strlit "rep".
Definition choose_rep :=If (Cmp Lower (FrameCode.field ev 192) (ref rep))
   (Assign Local rep (FrameCode.field ev 192)) Skip.
Definition repay p :=
 Dec rep One (FrameCode.field ev 72) (Seq choose_rep
 (Seq (FrameStore.put ev 64 (Op Add [FrameCode.field ev 64;ref rep]))
 (Seq (FrameStore.put ev 72 (Op Sub [FrameCode.field ev 72;ref rep]))
 (Seq (FrameStore.put ev 192 (Op Sub [FrameCode.field ev 192;ref rep])) p)))).
Definition cl := strlit "cl".
Definition no := strlit "n".
Definition tab := strlit "p".
Definition ix := strlit "i".
Definition log_next := Seq
 (syntax (Some None) (strlit "log_append")
   [Var Global ev;panLang.Load One (Op Add [ref tab;Panop Mul [ref ix;lit 8]])])
 (Assign Local ix (Op Add [ref ix;lit 1])).
Definition logs := While (Cmp Less (ref ix) (ref no)) log_next.
Definition end_logs := Seq (move_cell 96)
 (Seq (syntax (Some None) (strlit "htab_union_into") [FrameCode.field ev 136;read_child 136]) success).
Definition append_logs :=Dec cl One (read_child 88)
 (Dec no One (at_key cl 8) (Dec tab One (at_key cl 0) (Dec ix One (lit 0)
 (Seq logs end_logs)))).
Definition join :=Seq (invoke1 back (ref child)) (Seq (move_cell 192) (repay append_logs)).
Lemma share_code :routine guestFn_incorporate_child_on_error=share.
Proof. reflexivity. Qed.
Lemma join_code :routine guestFn_incorporate_child_on_success=join.
Proof. reflexivity. Qed.
Lemma found s key b i v :has key b s->eval s (at_key key i)=Some v->
 v=V (read (image s) b i).
Proof.
 intros P X. destruct (Access.load _ _ _ X) as (w&E&_&T).
 pose proof (WordData.add _ _ _ _ _ (var _ _ _ P) (lit_ok s i)) as K.
 unfold gives,V in K. rewrite K in E. injection E as E;subst w.
 rewrite T. unfold V,read;cbn [image mem]. destruct (memory _ _);reflexivity.
Qed.
Lemma store_add s a b i p r t :ptr (image s) ev a->has child b s->
 run (Seq (move_cell i) p) s r t->
 exists u,image u=accumulate (image s) a b i /\ locals u=locals s /\ run p u r t /\ run (move_cell i) s None u.
Proof.
 intros P B E.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W0 M]|(u&M&F)].
 - destruct (FrameStore.store _ _ _ _ _ _ _ P M) as (z&Z&C).
   destruct (atom_add _ _ _ _ Z) as (x&X). contradiction (W0 (proj1 (C x X))).
 - destruct (FrameStore.store _ _ _ _ _ _ _ P M) as (z&Z&C).
   destruct (atom_add _ _ _ _ Z) as (d0&X).
   destruct (C _ X) as [_ [L Y]]. subst z.
 destruct (FrameStore.sum _ _ _ _ Z) as (x&y&H&G&K).
 pose proof (FrameStore.scalar s _ _ a _ P H) as R.
 pose proof (found _ _ _ _ _ B G) as N.
 injection R as ->;injection N as ->;injection K as ->. exists u;auto.
Qed.
