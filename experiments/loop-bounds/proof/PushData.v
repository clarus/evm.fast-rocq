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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable OpIndex ExpChecked BasicGas Epilogue FrameChain FrameRefund FrameVisits CoreWrites DispatchMap JumpSlot JumpCheck PushWorld PushChecked SwapRule SwapLimit SwapNext SwapChecked StackMap LongMod Buffer NoEvmErr PushCode DigitsArea LongGrade GradeTrap FrameStore FrameCongruence Trap AccessNote BorrowTemp MarkBack HeapExact LoadTemp .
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
Import LoadTemp.

Definition push:=strlit "op_push".
Definition test:=If (Cmp Equal (ref bytes) (lit 0))
 (issue charge [lit 2]) (issue charge [lit 3]).
Lemma paid J:checks J->ensures J Charged test Open Charged.
Proof.
 intros M. apply (GradeRules.choose _ _ _ _ _ _ Charged Charged _);
 [| |reflexivity];apply (GradeInvoke.direct _ _ _ _ (Some None) Open Charged Charged Charged);
 try reflexivity;intros s vs H;injection H as <-;[exact (M (W 2))|exact (M (W 3))].
Qed.
Lemma kept s t x :proper s->has bytes x s->run test s None t->has bytes x t.
Proof.
 intros P A E. destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&_&U);destruct (negb _);
 destruct (FrameCall.regular _ _ _ _ P U) as (vs&u&_&_&->);exact A.
Qed.
Definition proved J:=forall i,i<=32->callee J push [V (W i)] Charged.
Theorem checked Q:StackMap.stack_guard Q->temporary Q->proved (with_guard Q).
Proof.
 intros M A i H s k r t P I R (p&l0&ret0&L&E&_).
 unfold lookup_code,push in L;rewrite code_op_push in L. cbn [Witness.binding guestFn_op_push] in L.
 destruct (_ && _)%bool in L;[|discriminate L]. injection L as X B Y;subst p l0 ret0.
 match type of E with run _ ?u _ _=>set (m0:=u) in * end.
 cbn [routine guestFn_op_push panLang.body] in E.
 assert (U:has_level (with_guard Q) Open k (image m0)) by (exists k;split;[exact I|split;[reflexivity|exact R]]).
 pose proof (paid _ (CoreWrites.checks _ (proj1 (proj2 M))) m0 k) as D.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W0 F]|(u&F&J)].
 - specialize (D _ _ P U F);destruct r;[exact D|contradiction].
 - eapply run_temp;[exact A|exact (outcome_ok _ m0 _ _ P F)|exact (D _ _ P U F)| |exact (tail _ (Op Add [lit 1;ref bytes]) M)|exact J].
   right;split;[reflexivity|exists i;split;[exact (kept m0 _ (W i) P eq_refl F)|exact H]].
Qed.
