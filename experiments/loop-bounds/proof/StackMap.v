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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable OpIndex ExpChecked BasicGas Epilogue FrameChain FrameRefund FrameVisits CoreWrites DispatchMap JumpSlot JumpCheck PushWorld PushChecked SwapRule SwapLimit SwapNext SwapChecked.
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

Definition pending := [
 (strlit "op_addmod",Terminal);
 (strlit "op_balance",Terminal);
 (strlit "op_blobbasefee",Terminal);
 (strlit "op_blockhash",Terminal);
 (strlit "op_call",Terminal);
 (strlit "op_callcode",Terminal);
 (strlit "op_calldatacopy",Terminal);
 (strlit "op_calldataload",Terminal);
 (strlit "op_codecopy",Terminal);
 (strlit "op_create",Terminal);
 (strlit "op_create2",Terminal);
 (strlit "op_delegatecall",Terminal);
 (strlit "op_div",Terminal);
 (strlit "op_extcodecopy",Terminal);
 (strlit "op_extcodehash",Terminal);
 (strlit "op_extcodesize",Terminal);
 (strlit "op_keccak",Terminal);
 (strlit "op_log",Terminal);
 (strlit "op_mcopy",Terminal);
 (strlit "op_mload",Terminal);
 (strlit "op_mod",Terminal);
 (strlit "op_mstore",Terminal);
 (strlit "op_mstore8",Terminal);
 (strlit "op_mulmod",Terminal);
 (strlit "op_push",Terminal);
 (strlit "op_return",Terminal);
 (strlit "op_returndatacopy",Terminal);
 (strlit "op_revert",Terminal);
 (strlit "op_sdiv",Terminal);
 (strlit "op_selfbalance",Terminal);
 (strlit "op_selfdestruct",Terminal);
 (strlit "op_sload",Terminal);
 (strlit "op_smod",Terminal);
 (strlit "op_sstore",Terminal);
 (strlit "op_staticcall",Terminal);
 (strlit "op_tload",Terminal);
 (strlit "op_tstore",Terminal)].
Definition extended := line (line (line (line (line ExpChecked.extended
 JumpSlot.jump Charged) JumpSlot.jumpi Charged) SwapLimit.sw Charged) SwapLimit.swn Charged)
 SwapChecked.exchange Charged.
Definition combined := install extended pending.
Lemma dispatch : unit combined FrameCode.op=Some Terminal.
Proof. vm_cast_no_check (eq_refl (Some Terminal)). Qed.
Lemma counted : (List.length OpIndex.names,List.length (certified extended),
  open_set extended)=(87%nat,50%nat,List.map fst pending).
Proof. vm_cast_no_check (eq_refl (87%nat,50%nat,List.map fst pending)). Qed.
Definition stack_guard Q := BasicGas.access Q /\ CoreWrites.allowed Q /\
 PushWorld.discipline Q /\ SwapRule.preserved Q.
Definition ready_guard Q :=
 FrameVisits.start (with_guard Q) /\ FrameRefund.stable Q /\ Epilogue.rule Q /\ stack_guard Q.
Local Opaque combined ExpChecked.extended ExpChecked.common.
Lemma shared Q : stack_guard Q->GradeTable.sound (with_guard Q) extended.
Proof.
 intros [A [B [C D]]]. pose proof (CoreWrites.checks _ B) as K.
 pose proof (BasicGas.basic _ A B (PushChecked.checked _ C)) as M.
 pose proof (ExpChecked.pool _ K M) as T.
 assert (U:SwapLimit.rules Q) by (split;[exact A|split;[exact C|split;assumption]]).
 unfold extended. repeat apply GradeTable.line_ok.
 - exact (ExpChecked.checked _ K M).
 - exact (JumpCheck.plain_checked _ A K T).
 - exact (JumpCheck.branch_checked _ A K T).
 - exact (SwapLimit.checked _ U).
 - exact (SwapNext.checked _ U T).
 - exact (SwapChecked.checked _ U T).
Qed.
Theorem action_ok Q : stack_guard Q->correct (with_guard Q) pending->
 action (with_guard Q) FrameCode.op FrameFields.ready.
Proof.
 intros C H. assert (B:sound (with_guard Q) (install extended pending)).
 { apply installation;[exact (shared _ C)|exact H]. }
 exact (Grade.function _ _ _ (GradeTable.selected _ combined _ _
   (CoreWrites.checks _ (proj1 (proj2 C))) B dispatch) (or_introl eq_refl)).
Qed.
Theorem frames Q : ready_guard Q ->correct (with_guard Q) pending ->
 action (with_guard Q) FrameCode.finish subframe ->
 StageBudget LayerBound.frames (2^77).
Proof.
 intros (I&X&R&A) H F.
 exact (Epilogue.allowance Q I X R (action_ok _ A H) F).
Qed.
