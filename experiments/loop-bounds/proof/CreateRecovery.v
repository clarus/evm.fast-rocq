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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Triple Carried.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice InheritCost FinishCode FinishLocals SwitchFrame InheritLogs ExpChecked PushChecked FinishGrade ReleaseMarks PaintCode PaintWord PaintLoop PaintEffect Buffer PushCode PushWorld ReturnCopy CopyStep ResumeRule ResumePaid ResumeBranch FinishResume NoEvmErr CreateDrop CreateRule.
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
Import InheritCode.
Import RefundChoice.
Import InheritCost.
Import FinishCode.
Import FinishLocals.


Import FinishGrade.



Import ResumeRule.
Implicit Types (R:World->list Pair->Prop).
Import ResumePaid.

From Candidate Require Import FeeTable.




Lemma reset_ok Q s g fs r t : CreateRule.restored Q->proper s->CreateRule.valid Q (image s) g fs->
 read (image s) (cont g) 16=W 2->has snap (read (image s) (cont g) 96) s->
 Trap.relevant r->run reset s r t->
 r=None /\ CreateRule.settled Q (image s) g fs (image t) /\ locals t=locals s.
Proof.
 intros M P I K H Z E.
 pose proof (CreateDrop.regular FinishCode.restore _ _ _ _
   ltac:(unfold NoEvmErr.roots;right;right;left;reflexivity) P Z E) as B. subst r.
 destruct (FrameCall.regular _ _ _ _ P E) as (vs&u&G&D&->).
 cbn [OPT_MMAP] in G. change (eval s (ref snap)=Some (V (read (image s) (cont g) 96))) in H.
 rewrite H in G;injection G as <-.
 split;[reflexivity|split;[exact (CreateRule.neutral _ _ _ _ _ I (M _ _ _ _ P I K D))|reflexivity]].
Qed.
Lemma caught Q s g fs r t : CreateRule.rules Q->proper s->CreateRule.valid Q (image s) g fs->
 read (image s) (cont g) 16=W 2->has snap (read (image s) (cont g) 96) s->
 Trap.relevant r->run catch s r t->
 r=None /\ CreateRule.settled Q (image s) g fs (image t) /\ locals t=locals s.
Proof.
 intros [M [A B]] P I K H Z E.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&F)].
 - contradiction (W (proj1 (reset_ok _ _ _ _ _ _ A P I K H Z Y))).
 - destruct (reset_ok _ _ _ _ None _ A P I K H Logic.I Y) as [_ [T L]].
   pose proof (proj1 T) as V0. destruct (proj1 V0) as [[U _] [_ [_ [b D]]]].
   destruct (CreateDrop.drop _ _ _ _ _ (outcome_ok _ _ _ _ P Y) U D Z F) as [-> R0].
   split;[reflexivity|split].
   + exact (CreateRule.trans _ _ _ _ _ _ T (CreateRule.dropped _ _ _ _ _ M V0 R0)).
   + destruct (FrameStep.pair _ _ _ _ F) as (h1&E1&B1).
     destruct (FrameCall.regular _ _ _ _ (outcome_ok _ _ _ _ P Y) E1) as (vs&v&G&J&->).
     set (s0:=set_locals (locals u) v) in *.
     assert (C:proper s0) by exact (FrameCall.after _ _ _ _ (outcome_ok _ _ _ _ P Y) J).
     destruct (FrameStep.pair _ _ _ _ B1) as (h2&E2&B2).
     destruct (FrameCall.regular _ _ _ _ C E2) as (vs1&v1&G1&J1&->).
     destruct (FrameStep.pair _ _ _ _ B2) as (h3&E3&B3).
     destruct (proj1 V0) as [[U0 _] _].
     injection G as <-. destruct (FrameRefill.refilled _ _ _ U0 J) as (w&Y0).
     assert (T0:ptr (image s0) ev (exec g)) by (change (ptr (image v) ev (exec g));rewrite Y0;exact U0).
     cbn [OPT_MMAP] in G1. destruct (eval s0 (ref err));[|discriminate G1]. injection G1 as <-.
     destruct (CreateDrop.scalar _ _ _ J1) as (w0&->).
     destruct (FrameRefill.halted _ _ _ _ T0 J1) as (x&Y1).
     set (s1:=set_locals (locals s0) v1) in *.
     assert (T1:ptr (image s1) ev (exec g)) by (change (ptr (image v1) ev (exec g));rewrite Y1;exact T0).
     assert (T2:ptr (image s1) empty b) by (change (ptr (image v1) empty b);rewrite Y1;
       change (ptr (image v) empty b);rewrite Y0;exact D).
     destruct (FrameStore.stored s1 ev 120 (Var Global empty) _ _ _ _ T1 T2 E3) as [_ [W0 W1]].
     assert (T3:ptr (image h3) ev (exec g)) by (rewrite W0;exact T1).
     destruct (FrameStore.stored _ _ _ _ _ _ _ _ T3 (lit_ok h3 0) B3) as [_ [_ W2]].
     rewrite W2,W1. exact L.
Qed.
