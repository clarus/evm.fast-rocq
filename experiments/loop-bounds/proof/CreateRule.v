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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice InheritCost FinishCode FinishLocals SwitchFrame InheritLogs ExpChecked PushChecked FinishGrade ReleaseMarks PaintCode PaintWord PaintLoop PaintEffect Buffer PushCode PushWorld ReturnCopy CopyStep ResumeRule ResumePaid ResumeBranch FinishResume NoEvmErr CreateDrop.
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



Definition valid Q m g fs :=chain m g fs /\ Q m (g::fs).
Definition same_cont m g m1 :=forall i,i<104->read m1 (cont g) i=read m (cont g) i.
Definition settled Q m g fs m1 :=valid Q m1 g fs /\ same_cont m g m1 /\
 total m1 (g::fs)<=total m (g::fs).
Lemma id Q m g fs :valid Q m g fs->settled Q m g fs m.
Proof. intros H. split;[exact H|split;[intros i _;reflexivity|lia]]. Qed.
Lemma trans Q m g fs m1 m2 :settled Q m g fs m1->settled Q m1 g fs m2->settled Q m g fs m2.
Proof.
 intros [_ [A B]] [C [D E]]. split;[exact C|split;[intros i H;rewrite D,A by exact H;reflexivity|lia]].
Qed.
Definition untouched Q m g fs m1 :=PushWorld.same_key m m1 /\ preserved m m1 (g::fs) /\ Q m1 (g::fs).
Lemma neutral Q m g fs m1 :valid Q m g fs->untouched Q m g fs m1->settled Q m g fs m1.
Proof.
 intros [[[E F] [D [L [x X]]]] _] [Y [K T]].
 split;[split;[|exact T]|split].
 - split;[split;apply Y;[discriminate|exact E|discriminate|exact F]|split;[exact D|]].
   split;[exact (retain _ _ _ _ (link_eq _ _ _ _ K) (shrink _ _ _ _ K) L)|].
   exists x;apply Y;[discriminate|exact X].
 - intros i H;apply (ck _ _ _ _ _ K H).
 - rewrite (FrameCongruence.saved _ _ _ K);lia.
Qed.
Definition stable Q :=forall m g fs m1,valid Q m g fs->CreateDrop.stopped m (exec g) m1->Q m1 (g::fs).
Lemma fields m g m1 :separate g->CreateDrop.stopped m (exec g) m1->
 steady m g m1 /\ same_cont m g m1 /\ gas m1 g<=gas m g.
Proof.
 intros S (w&x&y&b&->). split.
 - unfold erased,halt_at,FrameRefill.move.
   repeat match goal with
    | |- steady ?a ?f (write ?c _ _ _) =>first [apply FuelMove.on_ev;[assumption|lia|lia]|
      eapply FuelMove.trans with (m1:=c);[|apply FuelMove.on_ev;[assumption|lia|lia]]]
   end.
 - split.
   + intros i H. unfold erased,halt_at,FrameRefill.move.
     repeat rewrite cc_stable by (try assumption;lia);reflexivity.
   + eapply N.le_trans;[apply (FrameRefund.after_event (FrameRefill.move m (exec g) w) g);constructor|].
     apply FrameRefund.after_refill.
Qed.
Theorem dropped Q m g fs m1 :stable Q->valid Q m g fs->CreateDrop.stopped m (exec g) m1->
 settled Q m g fs m1.
Proof.
 intros M A X. pose proof (proj1 A) as C. pose proof (proj1 (proj2 C)) as K.
 assert (S:separate g) by (inversion K;assumption).
 destruct (fields _ _ _ S X) as [[U T] [H Y]].
 destruct (preserve _ _ _ _ U C) as [B D].
 split;[exact (conj B (M _ _ _ _ A X))|split;[exact H|]].
 cbn [total];rewrite D;unfold weight;rewrite T;lia.
Qed.
Definition restored Q :=forall s g fs t,proper s->valid Q (image s) g fs->
 read (image s) (cont g) 16=W 2->
 returns s FinishCode.restore [V (read (image s) (cont g) 96)] t->untouched Q (image s) g fs (image t).
Definition created Q :=forall s g fs r t,proper s->valid Q (image s) g fs->
 read (image s) (cont g) 16=W 2->read (image s) (exec g) 160=W 0->
 from s create [V (read (image s) (cont g) 40);V (exec g)] r t->Trap.relevant r->
 settled Q (image s) g fs (image t).
Definition rules Q :=stable Q /\ restored Q /\ created Q.
