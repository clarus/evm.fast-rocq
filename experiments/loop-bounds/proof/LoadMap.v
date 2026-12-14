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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable OpIndex ExpChecked BasicGas Epilogue FrameChain FrameRefund FrameVisits CoreWrites DispatchMap JumpSlot JumpCheck PushWorld PushChecked SwapRule SwapLimit SwapNext SwapChecked StackMap LongMod Buffer NoEvmErr PushCode DigitsArea LongGrade GradeTrap FrameStore FrameCongruence Trap AccessNote BorrowTemp MarkBack HeapExact LoadTemp PushData OpcodeRange OpcodeTree .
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

Definition guard Q:=StackMap.stack_guard Q /\ LongGrade.workspace Q /\ AccessNote.note_rule Q /\ LoadTemp.temporary Q.
Definition extended:=line AccessNote.extended LoadTemp.calldata Charged.
Lemma shared Q:guard Q->GradeTable.sound (with_guard Q) extended.
Proof.
 intros (A&B&C&D). apply GradeTable.line_ok;[|exact (LoadTemp.load _ A D)].
 apply GradeTable.inferred;[exact (CoreWrites.checks _ (proj1 (proj2 A)))|].
 exact (line_ok _ _ _ _ (GradeTrap.checked _ A B) (AccessNote.checked _ C)).
Qed.
Definition pending := [
 (strlit "op_balance",Terminal);
 (strlit "op_call",Terminal);
 (strlit "op_callcode",Terminal);
 (strlit "op_calldatacopy",Terminal);
 (strlit "op_codecopy",Terminal);
 (strlit "op_create",Terminal);
 (strlit "op_create2",Terminal);
 (strlit "op_delegatecall",Terminal);
 (strlit "op_extcodecopy",Terminal);
 (strlit "op_extcodehash",Terminal);
 (strlit "op_extcodesize",Terminal);
 (strlit "op_keccak",Terminal);
 (strlit "op_mcopy",Terminal);
 (strlit "op_mload",Terminal);
 (strlit "op_mstore",Terminal);
 (strlit "op_mstore8",Terminal);
 (strlit "op_return",Terminal);
 (strlit "op_returndatacopy",Terminal);
 (strlit "op_revert",Terminal);
 (strlit "op_selfbalance",Terminal);
 (strlit "op_selfdestruct",Terminal);
 (strlit "op_sload",Terminal);
 (strlit "op_sstore",Terminal);
 (strlit "op_staticcall",Terminal);
 (strlit "op_tload",Terminal);
 (strlit "op_tstore",Terminal)].
Definition combined := install extended pending.
Lemma dispatch : OpcodeTree.fits combined.
Proof. unfold OpcodeTree.fits. vm_cast_no_check (eq_refl (Some Closed,Some Closed,Some Closed,Some Closed)). Qed.
Definition additional := [(PushData.push,Charged);(OpcodeTree.log,Terminal)].
Lemma counted : (List.length OpIndex.names,List.length (certified extended),
  open_set (install extended additional))=(87%nat,59%nat,List.map fst pending).
Proof. vm_cast_no_check (eq_refl (87%nat,59%nat,List.map fst pending)). Qed.

Theorem action_ok Q:guard Q->correct (with_guard Q) pending->
 OpcodeRange.bounded (with_guard Q) OpcodeTree.log 4 Terminal->
 action (with_guard Q) FrameCode.op FrameFields.ready.
Proof.
 intros M H Z. pose proof (proj1 M) as C.
 exact (OpcodeTree.action_ok _ _ (CoreWrites.checks _ (proj1 (proj2 C)))
   (installation _ _ _ (shared _ M) H) dispatch (PushData.checked _ C (proj2 (proj2 (proj2 M)))) Z).
Qed.
