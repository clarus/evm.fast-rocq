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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable OpIndex ExpChecked BasicGas Epilogue FrameChain FrameRefund FrameVisits CoreWrites DispatchMap JumpSlot JumpCheck PushWorld PushChecked SwapRule SwapLimit SwapNext SwapChecked StackMap LongMod Buffer NoEvmErr PushCode DigitsArea LongGrade GradeTrap FrameStore FrameCongruence Trap AccessNote BorrowTemp MarkBack HeapExact LoadTemp PushData OpcodeRange OpcodeTree LoadMap MemoryRule MemoryWrite IssueCharge StoreOpcode EndFrame EndOpcode CopyOpcode MemoryMap Store256 StoreBytes SafeCall PaintEffect PaintCode PaintLoop PaintWord LowerWrite KeySpace Transient StorageMap OnlyEvm ReadOnly CellVars WorldFlow DigitsScope ScalarGlobal AccountOpen AccountChecked MaskEffect.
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


Implicit Types (f g:Pair) (vs:list (panSem.v 64)).

Definition rules Q:=StorageMap.rules Q /\ MaskEffect.rule Q /\ AccountOpen.rules Q.
Definition extended:=install StorageMap.extended AccountChecked.handlers.
Lemma shared Q:rules Q->GradeTable.sound (with_guard Q) extended.
Proof.
 intros (A&B&C). apply installation;[exact (StorageMap.shared _ A)|].
 apply AccountChecked.verified. exact (conj (proj1 (proj1 (proj1 A))) (conj B C)).
Qed.
Definition pending := [
 (strlit "op_call",Terminal);
 (strlit "op_callcode",Terminal);
 (strlit "op_create",Terminal);
 (strlit "op_create2",Terminal);
 (strlit "op_delegatecall",Terminal);
 (strlit "op_extcodecopy",Terminal);
 (strlit "op_keccak",Terminal);
 (strlit "op_mcopy",Terminal);
 (strlit "op_selfdestruct",Terminal);
 (strlit "op_sload",Terminal);
 (strlit "op_sstore",Terminal);
 (strlit "op_staticcall",Terminal);
 (strlit "op_tstore",Terminal)].
Definition combined := install extended pending.
Lemma dispatch : OpcodeTree.fits combined.
Proof. unfold OpcodeTree.fits. vm_cast_no_check (eq_refl (Some Closed,Some Closed,Some Closed,Some Closed)). Qed.
Definition additional := [(PushData.push,Charged);(OpcodeTree.log,Terminal)].
Lemma counted : (List.length OpIndex.names,List.length (certified extended),
  open_set (install extended additional))=(87%nat,72%nat,List.map fst pending).
Proof. vm_cast_no_check (eq_refl (87%nat,72%nat,List.map fst pending)). Qed.

Theorem action_ok Q:rules Q->GradeTable.correct (with_guard Q) pending->
 OpcodeRange.bounded (with_guard Q) OpcodeTree.log 4 Terminal->
 action (with_guard Q) FrameCode.op FrameFields.ready.
Proof.
 intros M H Z. pose proof (proj1 (proj1 (proj1 M))) as B. pose proof (proj1 B) as C.
 exact (OpcodeTree.action_ok _ _ (CoreWrites.checks _ (proj1 (proj2 C)))
   (installation _ _ _ (shared _ M) H) dispatch (PushData.checked _ C (proj2 (proj2 (proj2 B)))) Z).
Qed.
