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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas ExpChecked Quartet JumpSlot.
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
Import FrameLocal.
Import JumpSlot.

Lemma prefix J e p q : ensures J Charged p Charged Closed->progress J q Charged->
 progress J (Seq (If e p Skip) q) Charged.
Proof.
 intros M H s k r t P I X E. destruct (Unpack.separate _ _ _ _ _ E) as [[B Y]|(u&Y&G)];
 destruct (FrameFields.fork _ _ _ _ _ _ Y) as (w&_&U);destruct (negb _).
 - exact (M _ _ _ _ P I U).
 - destruct (LoopCases.skip _ _ _ U) as [T _]. contradiction.
 - destruct (M _ _ _ _ P I U) as (n&_&T);contradiction.
 - destruct (LoopCases.skip _ _ _ U) as [_ ->];exact (H _ _ _ _ P I X G).
Qed.
Lemma store_pc Q : BasicGas.access Q ->
 progress (with_guard Q) (Seq (put ev 0 (RField 0 (ref dest))) (panLang.Return (lit 0))) Charged.
Proof.
 intros M s k r t P (n&(f&fs&C&H&->)&B&R) [x X] E.
 destruct (FrameStore.saved _ _ _ _ _ _ _ _ _ (proj1 (proj1 C)) X E) as (u&Y&_&T).
 destruct (LoopCases.ret _ _ _ _ _ (lit_ok u 0) T) as [-> ->].
 destruct (fixed _ _ _ _ 0 x C R ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
   (proj1 (M _ _ _ C H R) x)) as (b&N&L&Z).
 exists b;split;[|split;[lia|]].
 - change (with_guard Q (image u) b);rewrite Y;exact N.
 - change (ready (image u));rewrite Y;exact Z.
Qed.
Lemma jump_code Q : BasicGas.access Q->specification (with_guard Q) valid Open->
 progress (with_guard Q) JumpSlot.code Charged.
Proof.
 intros M V0. apply JumpSlot.bind;[discriminate|exact V0| |auto].
 apply prefix;[apply GradeRules.throw|apply store_pc,M].
Qed.
Definition required := (ExpChecked.common valid,ExpChecked.common (strlit "u256_is_zero")).
Lemma data : required=(Some Open,Some Open).
Proof. vm_cast_no_check (eq_refl (Some Open,Some Open)). Qed.
Local Opaque ExpChecked.common.
Lemma two (a1 a2:option Level) : (a1,a2)=(Some Open,Some Open)->a1=Some Open /\ a2=Some Open.
Proof. intros H;injection H as -> ->;auto. Qed.
Theorem plain_checked Q : BasicGas.access Q->GradeTable.checks (with_guard Q)->
 sound (with_guard Q) ExpChecked.common->specification (with_guard Q) jump Charged.
Proof.
 intros A B M. apply (GradeRules.sound _ _ _ _ plain_code).
 change (ensures (with_guard Q) Charged plain Open Closed).
 apply JumpSlot.pop;[exact (BasicGas.pop _ A)|].
 apply JumpSlot.debit;[exact B|reflexivity|].
 apply jump_code;[exact A|exact (M _ _ (proj1 (two _ _ data)))].
Qed.
Theorem branch_checked Q : BasicGas.access Q->GradeTable.checks (with_guard Q)->
 sound (with_guard Q) ExpChecked.common->specification (with_guard Q) jumpi Charged.
Proof.
 intros A B M. apply (GradeRules.sound _ _ _ _ branch_code).
 change (ensures (with_guard Q) Charged branch Open Closed).
 apply JumpSlot.pop;[exact (BasicGas.pop _ A)|].
 apply JumpSlot.bind;[discriminate|exact (BasicGas.pop _ A)| |auto].
 apply JumpSlot.debit;[exact B|reflexivity|].
 apply JumpSlot.bind;[discriminate|exact (M _ _ (proj2 (two _ _ data)))| |auto].
 apply prefix;[|apply jump_code;[exact A|exact (M _ _ (proj1 (two _ _ data)))]].
 eapply GradeRules.seq;[|apply (GradeRules.exit _ _ _ Charged);reflexivity].
 apply (GradeInvoke.direct _ _ _ _ (Some None) Charged Open Charged Charged);
 try reflexivity. intros s vs H. exact (BasicGas.counter Q A vs).
Qed.
