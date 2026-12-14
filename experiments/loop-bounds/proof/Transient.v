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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable OpIndex ExpChecked BasicGas Epilogue FrameChain FrameRefund FrameVisits CoreWrites DispatchMap JumpSlot JumpCheck PushWorld PushChecked SwapRule SwapLimit SwapNext SwapChecked StackMap LongMod Buffer NoEvmErr PushCode DigitsArea LongGrade GradeTrap FrameStore FrameCongruence Trap AccessNote BorrowTemp MarkBack HeapExact LoadTemp PushData OpcodeRange OpcodeTree LoadMap MemoryRule MemoryWrite IssueCharge StoreOpcode EndFrame EndOpcode CopyOpcode MemoryMap Store256 StoreBytes SafeCall PaintEffect PaintCode PaintLoop PaintWord LowerWrite KeySpace StorageKey StorageWord ReadOnly.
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
Import PushData GradeTable Grade.
Implicit Types (lo hi:N).
Import OpcodeRange.
Import OpcodeTree.
Import Grade GradeTable DispatchMap FrameContract.
Import FrameFields WordData.
Implicit Types (base:word 64) (width len:N).
Import KeySpace.

Definition lookup:=GradeTable.line (GradeTable.line ExpChecked.common ReadOnly.look Open) mk Open.
Lemma access:GradeTable.unit lookup KeySpace.get=Some Open.
Proof. vm_cast_no_check (eq_refl (Some Open)). Qed.
Lemma retrieve Q:StackMap.stack_guard Q->lease Q buf 56->
 specification (with_guard Q) KeySpace.get Open.
Proof.
 intros M A. exact (GradeTable.selected _ _ _ _ (CoreWrites.checks _ (proj1 (proj2 M)))
  (GradeTable.line_ok _ _ _ _ (GradeTable.line_ok _ _ _ _ (LoadTemp.shared _ M) (ReadOnly.access _)) (StorageKey.protect _ A)) access).
Qed.
Theorem read Q:StackMap.stack_guard Q->lease Q buf 56->lease Q work 32->
 specification (with_guard Q) tload Charged.
Proof.
 intros M A B. apply (GradeRules.sound _ _ _ _ code_op_tload).
 cbn [routine guestFn_op_tload panLang.body].
 apply (GradeInvoke.binding _ _ _ _ _ _ _ Open Open Open Closed);
 [intros s vs _;apply BasicGas.pop;exact (proj1 M)|reflexivity|].
 eapply GradeRules.seq.
 - apply (GradeInvoke.direct _ _ _ _ (Some None) Open Charged Charged Charged);
   try reflexivity. intros s vs F. injection F as <-. exact (CoreWrites.checks _ (proj1 (proj2 M)) (W 100)).
 - apply StorageWord.store;[exact B|]. apply GradeRules.dec.
   apply (GradeInvoke.binding _ _ _ _ _ _ _ Charged Open Charged Closed);
   [intros s vs _;exact (retrieve _ M A vs)|reflexivity|].
   exact (LoadTemp.tail _ (lit 1) M).
Qed.
