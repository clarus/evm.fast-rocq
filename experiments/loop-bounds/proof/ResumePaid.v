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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice InheritCost FinishCode FinishLocals SwitchFrame InheritLogs ExpChecked PushChecked FinishGrade ReleaseMarks PaintCode PaintWord PaintLoop PaintEffect Buffer PushCode PushWorld ReturnCopy CopyStep ResumeRule.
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

Definition stage R k r m :=post (with_guard R) Open Open k r m.
Lemma good Q m0 g R f fs s r t :rollback Q->accept Q m0 g R->InheritLogs.rule R->
 proper s->picked Q m0 f g fs (image s)->has child (exec g) s->
 run (issue receive [ref child]) s r t->stage R (budget m0 g f fs) r (image t).
Proof.
 intros M A L P X H E.
 destruct (Unpack.direct (Some None) _ _ _ _ _ P E) as (u&z&(vs&F&D)&T).
 cbn [OPT_MMAP] in F. change (eval s (ref child)=Some (V (exec g))) in H. rewrite H in F;injection F as <-.
 destruct (before _ _ _ _ _ _ M X) as [C _].
 destruct (InheritLogs.returned _ _ f g _ _ L P (proj1 (proj1 C)) D) as (m&U&K).
 specialize (K _ (ResumeRule.after _ _ _ _ _ _ _ _ M A X U)).
 destruct T as [(v&->&[-> ->])|(Z&->&->)];[exact K|].
 destruct z as [[]|];try contradiction;exact K.
Qed.
Lemma failed Q m0 g R f fs s r t :rollback Q->accept Q m0 g R->
 proper s->picked Q m0 f g fs (image s)->has child (exec g) s->
 run (issue back [ref child]) s r t->stage R (budget m0 g f fs) r (image t).
Proof.
 intros M A P X H E. destruct (before _ _ _ _ _ _ M X) as [C _].
 destruct (InheritError.after _ _ _ _ _ P (proj1 (proj1 C)) H E) as [-> [-> _]].
 apply (ResumeRule.after _ _ _ _ _ _ _ _ M A X). apply InheritCost.failure.
Qed.
Lemma undo_first Q m0 g f fs s p r t :rollback Q->proper s->chain m0 g (f::fs)->Q m0 (g::f::fs)->
 image s=SwitchFrame.change m0 f->has child (exec g) s->Trap.relevant r->
 run (Seq (issue undo [ref child]) p) s r t->
 exists u,proper u /\ picked Q m0 f g fs (image u) /\ has child (exec g) u /\ run p u r t.
Proof.
 intros M P C X I H Z E.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&F)].
 - destruct (Unpack.direct (Some None) _ _ _ _ _ P Y) as (u&z&(vs&G&D)&T).
   cbn [OPT_MMAP] in G. change (eval s (ref child)=Some (V (exec g))) in H. rewrite H in G;injection G as <-.
   destruct T as [(v&_&[A _])|(B&->&_ )];[contradiction|].
   destruct (M _ _ _ _ C X _ _ _ P I D Z) as [[v ->] _]. contradiction.
 - destruct (FrameCall.regular _ _ _ _ P Y) as (vs&v&G&D&->).
   cbn [OPT_MMAP] in G. change (eval s (ref child)=Some (V (exec g))) in H. rewrite H in G;injection G as <-.
   exists (set_locals (locals s) v). split;[exact (FrameCall.after _ _ _ _ P D)|].
   split;[split;[exact C|split;[exact X|exact (rolled_back _ _ _ _ _ P I D)]]|].
   split;[exact H|exact F].
Qed.
