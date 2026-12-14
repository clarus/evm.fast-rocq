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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice InheritCost FinishCode FinishLocals SwitchFrame InheritLogs ExpChecked PushChecked FinishGrade ReleaseMarks PaintCode PaintWord PaintLoop PaintEffect Buffer PushCode PushWorld ReturnCopy CopyStep ResumeRule ResumePaid ResumeBranch FinishResume NoEvmErr CreateDrop CreateRule CreateRecovery CreateCatch CreatePrepare.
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







Definition resumed Q :=forall m0 g f fs,CreateRule.valid Q m0 g (f::fs)->
 exists R,ResumeBranch.rules Q m0 g R /\ (forall m gs,R m gs->Q m gs).
Definition rules Q := CreateRule.rules Q /\ resumed Q.
Lemma after Q s g f fs r t :resumed Q->proper s->CreateRule.valid Q (image s) g (f::fs)->
 opened (image s) g f s->Trap.relevant r->run to_parent s r t->
 exists k,with_guard Q (image t) k /\ k<total (image s) (g::f::fs).
Proof.
 intros M P I O Z E. destruct (M _ _ _ _ I) as (R&U&D).
 destruct I as [C X]. destruct (SwitchFrame.enter _ _ _ _ _ _ _ P C O E) as (u&P1&T&A&B).
 destruct (FinishResume.resume_ok _ _ _ _ _ _ _ _ _ U C X T A P1 Z B) as (k&(j&gs&H&L&J)&Y).
 exists k;split;[exists j,gs;split;[exact H|split;[apply D,L|exact J]]|exact Y].
Qed.
Lemma finished Q s g f fs r t :rules Q->proper s->CreateRule.valid Q (image s) g (f::fs)->
 Trap.relevant r->run body s r t->exists k,with_guard Q (image t) k /\ k<total (image s) (g::f::fs).
Proof.
 intros [M A] P I Z E.
 destruct (FinishLocals.arguments _ _ _ _ _ _ P (proj1 I) E) as (u&h&C&T&D&B&->).
 rewrite <-T in I,D |- *.
 destruct (Unpack.separate _ _ _ _ _ B) as [[W Y]|(v&Y&F)].
 - contradiction (W (proj1 (CreatePrepare.prefix _ _ _ _ _ _ _ M C I D Z Y))).
 - destruct (CreatePrepare.prefix _ _ _ _ _ None _ M C I D Logic.I Y) as [_ [[H [_ L]] O]].
   destruct (after _ _ _ _ _ _ _ A (outcome_ok _ _ _ _ C Y) H O Z F) as (k&J&N).
   exists k;split;[exact J|lia].
Qed.
Theorem cost Q s n vs r t :rules Q->proper s->with_guard Q (image s) n->subframe (image s)->
 Trap.relevant r->from s FrameCode.finish vs r t->strict (with_guard Q) s n t.
Proof.
 intros M P (g&fs&C&X&->) R Z (p&loc&ret&A&F&_).
 destruct (FrameChain.leaf _ _ _ C R) as (f&gs&->).
 unfold lookup_code,FrameCode.finish in A. rewrite code_finish_child in A.
 cbn [Witness.binding guestFn_finish_child] in A.
 destruct (_ && _)%bool;[|discriminate A]. injection A as K L U;subst p loc ret.
 match type of F with run _ ?h _ _ => exact (finished Q h g f gs _ _ M P (conj C X) Z F) end.
Qed.
Theorem checked Q :rules Q->action (with_guard Q) FrameCode.finish subframe.
Proof.
 intros M s k vs P I H. split.
 - intros t [v F]. exact (cost _ _ _ _ (Some (panSem.Return v)) _ M P I H Logic.I F).
 - intros v t F. destruct (cost _ _ _ _ (Some (Exception exception v)) _ M P I H eq_refl F) as (n&N&T).
   exists n;split;[exact N|lia].
Qed.
