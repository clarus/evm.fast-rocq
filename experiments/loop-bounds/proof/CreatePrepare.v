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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice InheritCost FinishCode FinishLocals SwitchFrame InheritLogs ExpChecked PushChecked FinishGrade ReleaseMarks PaintCode PaintWord PaintLoop PaintEffect Buffer PushCode PushWorld ReturnCopy CopyStep ResumeRule ResumePaid ResumeBranch FinishResume NoEvmErr CreateDrop CreateRule CreateRecovery CreateCatch.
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






Definition retain s t :=CreateCatch.keep [err;snap] s t.
Lemma switch m g f m1 s t :opened m g f s->CreateRule.same_cont m g m1->retain s t->opened m1 g f t.
Proof.
 intros O M K. unfold opened,shape,saved_marks,output,filled in *.
 destruct O as [[A [[B C] [D E]]] [U F]].
 rewrite !M by lia. repeat split;apply K;try assumption;
 unfold In;simpl;intros [Y|[Y|Y]];try discriminate;contradiction.
Qed.
Lemma choose s x p q r t :has kind x s->run (If is_create p q) s r t->
 (x=W 2 /\ run p s r t) \/ run q s r t.
Proof.
 intros A E. pose proof (WordData.compare s Equal _ _ _ _ (var _ _ _ A) (lit_ok s 2)) as L.
 pose proof (Unpack.choice _ _ _ _ _ _ _ L E) as U.
 change (if bool_decide (x=W 2) then run p s r t else run q s r t) in U.
 destruct (bool_decide _) eqn:B;[apply bool_decide_spec in B;auto|auto].
Qed.
Definition decide_body :=If (eq0 (read_child 160)) build reset.
Lemma decide_ok Q s g fs r t :CreateRule.rules Q->proper s->CreateRule.valid Q (image s) g fs->
 read (image s) (cont g) 16=W 2->has snap (read (image s) (cont g) 96) s->
 has msg (read (image s) (cont g) 40) s->has child (exec g) s->
 Trap.relevant r->run decide_body s r t->
 r=None /\ CreateRule.settled Q (image s) g fs (image t) /\ CreateCatch.keep [err] s t.
Proof.
 intros M P I K H X Y Z E. destruct (equal_case _ _ _ _ _ _ E) as [[W B]|(w&W&U&B)].
 - pose proof (found _ _ _ _ _ Y W) as V0. injection V0 as V0.
   exact (CreateCatch.trial _ _ _ _ _ _ M P I K (eq_sym V0) H X Y Z B).
 - destruct (CreateRecovery.reset_ok _ _ _ _ _ _ (proj1 (proj2 M)) P I K H Z B) as [-> [A L]].
   split;[reflexivity|split;[exact A|]]. intros j x _ R. exact (CellVars.read_set _ _ _ _ R L).
Qed.
Lemma prefix Q s g f fs r t :CreateRule.rules Q->proper s->CreateRule.valid Q (image s) g (f::fs)->
 details (image s) g f s->Trap.relevant r->run prepare s r t->
 r=None /\ CreateRule.settled Q (image s) g (f::fs) (image t) /\ opened (image t) g f t.
Proof.
 intros M P I [O [K X]] Z E. destruct (choose _ _ _ _ _ _ K E) as [[Y B]|B].
 - pose proof (proj1 (proj2 O)) as C. pose proof (proj1 (proj1 O)) as H.
   destruct (Unpack.scope _ _ _ _ _ _ _ B) as (v&u&V0&_&G&->).
   rewrite (found _ _ _ _ _ C V0) in G.
   set (s0:=set_var snap (V (read (image s) (cont g) 96)) s) in *.
   destruct (decide_ok _ s0 _ _ _ _ M P I Y (WordData.local _ _ _)
    (FrameFields.other s snap msg _ _ ltac:(discriminate) X)
    (FrameFields.other s snap child _ _ ltac:(discriminate) H) Z G) as [-> [D L]].
   split;[reflexivity|split;[exact D|]].
   apply (switch _ _ _ _ _ _ O (proj1 (proj2 D))).
   intros j w T U. apply FrameFields.save;[intro W;apply T;right;left;auto|].
   apply L;[intro W;apply T;destruct W;[left;assumption|contradiction]|].
   apply FrameFields.other;[intro W;apply T;right;left;auto|exact U].
 - destruct (LoopCases.skip _ _ _ B) as [-> ->]. exact (conj eq_refl (conj (CreateRule.id _ _ _ _ I) O)).
Qed.
