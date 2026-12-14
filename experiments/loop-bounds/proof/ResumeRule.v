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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice InheritCost FinishCode FinishLocals SwitchFrame InheritLogs ExpChecked PushChecked FinishGrade ReleaseMarks PaintCode PaintWord PaintLoop PaintEffect Buffer PushCode PushWorld ReturnCopy CopyStep.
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




(* Before incorporating a child, rollback can restore access lists. *)
Inductive interim m0 f g :World->Prop :=
 | just_switched : interim m0 f g (SwitchFrame.change m0 f)
 | rolled_back s t : proper s->image s=SwitchFrame.change m0 f->
   returns s undo [V (exec g)] t->interim m0 f g (image t).
Definition rollback Q :=forall m0 g f fs,chain m0 g (f::fs)->Q m0 (g::f::fs)->
 forall s r t,proper s->image s=SwitchFrame.change m0 f->
 from s undo [V (exec g)] r t->Trap.relevant r->
 (exists v,r=Some (panSem.Return v)) /\
 preserved (image s) (image t) (g::f::fs) /\ PushWorld.same_key (image s) (image t).
Definition picked Q m0 f g fs m :=
 chain m0 g (f::fs) /\ Q m0 (g::f::fs) /\ interim m0 f g m.
Definition fresh (Q:World->list Pair->Prop) m0 f g fs m :=
 chain m f fs /\ apart g f /\ total m (f::fs)+gas m g<total m0 (g::f::fs).
Lemma before Q m0 f g fs m :rollback Q->picked Q m0 f g fs m->fresh Q m0 f g fs m.
Proof.
 intros M [C [H A]]. destruct A as [|s t P I [v T]].
 - exact (SwitchFrame.next _ _ _ _ C).
 - destruct (M _ _ _ _ C H _ _ _ P I T Logic.I) as [_ [K Y]].
   destruct (SwitchFrame.next _ _ _ _ C) as [B [D W0]]. rewrite <-I in B,W0.
   pose proof (shrink _ _ _ _ K) as U. split.
   + destruct B as [[E F] [X [Z [x L]]]]. split.
     * split;apply Y;[discriminate|exact E|discriminate|exact F].
     * split;[exact X|split;[exact (retain _ _ _ _ (link_eq _ _ _ _ U) (shrink _ _ _ _ U) Z)|]].
       exists x;apply Y;[discriminate|exact L].
   + split;[exact D|]. rewrite (FrameCongruence.saved _ _ _ U). unfold gas.
     rewrite (ex _ _ _ _ 64 K),(ex _ _ _ _ 192 K) by lia. rewrite I in W0 |- *. exact W0.
Qed.
Definition accept Q m0 g (R:World->list Pair->Prop) :=forall f fs m m1,picked Q m0 f g fs m->refund m f g m1->
 R m1 (f::fs) /\ ready m1.
Definition budget m0 g f fs :=total m0 (g::f::fs)-1.
Lemma after Q m0 g R f fs m m1 :rollback Q->accept Q m0 g R->
 picked Q m0 f g fs m->refund m f g m1->
 has_level (with_guard R) Open (budget m0 g f fs) m1.
Proof.
 intros M A X K. destruct (before _ _ _ _ _ _ M X) as [B [D Y]].
 destruct (A _ _ _ _ X K) as [I Z]. destruct (combined _ _ _ _ _ B D K) as [N W0].
 exists (total m1 (f::fs));split.
 - exists f,fs;auto.
 - split;[unfold budget;lia|exact Z].
Qed.
