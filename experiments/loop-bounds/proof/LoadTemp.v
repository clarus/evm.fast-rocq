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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances DigitMemory HeapRoom .
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable OpIndex ExpChecked BasicGas Epilogue FrameChain FrameRefund FrameVisits CoreWrites DispatchMap JumpSlot JumpCheck PushWorld PushChecked SwapRule SwapLimit SwapNext SwapChecked StackMap LongMod Buffer NoEvmErr PushCode DigitsArea LongGrade GradeTrap FrameStore FrameCongruence Trap AccessNote BorrowTemp MarkBack HeapExact .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
Import FrameCode FrameFields FrameCall FrameContract.
Implicit Types (b k n:N).
Import Grade.
Implicit Types (l:Level).
Import GradeRules GradeInvoke.
From Candidate Require Import FeeTable.
Import GradeTable.
Implicit Types (D:grades).
Import GradeTable DispatchMap.
From Candidate Require Import RollOption.
From Candidate.Round Require Import LayerBound.
Implicit Types (Q:World->list Pair->Prop).
Import FrameChain Grade GradeTable.
Import LongGrade.
Import FrameStore FrameFields WordData.
Implicit Types (a:word 64) (i j:N) (fs:list Pair).
Import BorrowTemp MarkBack.
Implicit Types (e expr arg:exp 64).

Definition temporary Q :=forall m f fs,chain m f fs->Q m (f::fs)->ready m->
 exists a,ptr m HeapRoom.hp a /\ Buffer.area a 32 /\ PushCode.excludes (f::fs) a 32 /\
 (forall m1,FrameFields.reg m1=FrameFields.reg m->Buffer.limited a 32 (mem m) (mem m1)->Q m1 (f::fs)).
Lemma run_temp Q e expr arg amount p s k r t :temporary Q->proper s->
 has_level (with_guard Q) Charged k (image s)->amount_ok s amount->
 ensures (with_guard Q) Charged p Charged Closed->
 run (BorrowTemp.block e expr arg amount p) s r t->
 post (with_guard Q) Charged Closed k r (image t).
Proof.
 intros A P (l0&(f&fs&C&I&->)&L&R) D B E. apply Trap.required;intros T.
 destruct (A _ _ _ C I R) as (a&X&Y&Z&U).
 destruct (finished s t e expr arg amount p a r P T X Y D E) as (h1&h2&P1&G&H&K&M).
 assert (D1:FrameFields.reg (image h1)=FrameFields.reg (image s)) by exact G.
 destruct (PushWorld.guarded (image s) (image h1) _ _ C R
  ltac:(unfold PushWorld.same_key,ptr;rewrite D1;auto)
  (PushWorld.protect (image s) (image h1) _ _ _ Z H)) as (C1&R1&V0).
 rewrite M. refine (B _ _ _ _ P1 _ K).
 exists (total (image h1) (f::fs)). split;[|split;[lia|assumption]].
 exists f,fs;split;[exact C1|split;[exact (U _ D1 H)|reflexivity]].
Qed.
Definition finish e :=Seq (issue (strlit "stack_push") [ref xkey])
 (Seq (issue (strlit "pc_add") [e]) (panLang.Return (lit 0))).
Lemma tail Q e:StackMap.stack_guard Q->ensures (with_guard Q) Charged (finish e) Charged Closed.
Proof.
 intros (A&B&C&D). unfold finish. eapply GradeRules.seq.
 2:{ eapply GradeRules.seq;[|apply (GradeRules.exit _ _ _ Charged);reflexivity].
     apply (GradeInvoke.direct _ _ _ _ (Some None) Charged Open Charged Charged);try reflexivity.
     intros s vs H. apply BasicGas.counter,A. }
 apply (GradeInvoke.direct _ _ _ _ (Some None) Charged Open Charged Charged);try reflexivity.
 intros s vs H. apply PushChecked.checked,C.
Qed.
Lemma code_op_calldataload : FLOOKUP installed (strlit "op_calldataload")=Witness.binding guestFn_op_calldataload.
Proof. exact (eq_refl (Witness.binding guestFn_op_calldataload) <: FLOOKUP installed (strlit "op_calldataload")=Witness.binding guestFn_op_calldataload). Qed.
Lemma code_op_push : FLOOKUP installed (strlit "op_push")=Witness.binding guestFn_op_push.
Proof. exact (eq_refl (Witness.binding guestFn_op_push) <: FLOOKUP installed (strlit "op_push")=Witness.binding guestFn_op_push). Qed.
Definition calldata:=strlit "op_calldataload".
Lemma saturate :ExpChecked.common (strlit "sat_word")=Some Open.
Proof. vm_cast_no_check (eq_refl (Some Open)). Qed.
Local Opaque ExpChecked.common.
Lemma shared Q:StackMap.stack_guard Q->GradeTable.sound (with_guard Q) ExpChecked.common.
Proof.
 intros (A&B&C&_). exact (ExpChecked.pool _ (CoreWrites.checks _ B)
   (BasicGas.basic _ A B (PushChecked.checked _ C))).
Qed.
Theorem load Q:StackMap.stack_guard Q->temporary Q->specification (with_guard Q) calldata Charged.
Proof.
 intros M A. apply (GradeRules.sound _ _ _ _ code_op_calldataload).
 cbn [routine guestFn_op_calldataload panLang.body].
 apply (GradeInvoke.binding _ _ _ _ _ _ _ Open Open Open Closed);
 [intros s vs _;apply BasicGas.pop;exact (proj1 M)|reflexivity|].
 apply SwapRule.fee;[exact (CoreWrites.checks _ (proj1 (proj2 M)))|].
 apply GradeRules.dec. apply (GradeInvoke.binding _ _ _ _ _ _ _ Charged Open Charged Closed);
 [intros s vs _;exact (shared _ M _ _ saturate vs)|reflexivity|].
 intros s k r t P I E.
 eapply run_temp;[exact A|exact P|exact I|left;reflexivity|exact (tail _ (lit 1) M)|exact E].
Qed.
