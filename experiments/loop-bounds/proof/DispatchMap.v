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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable OpIndex ExpChecked BasicGas Epilogue FrameChain FrameRefund FrameVisits CoreWrites.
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
Import GradeTable.

From Candidate Require Import RollOption.
From Candidate.Round Require Import LayerBound.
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
 (strlit "op_exchange",Terminal);
 (strlit "op_extcodecopy",Terminal);
 (strlit "op_extcodehash",Terminal);
 (strlit "op_extcodesize",Terminal);
 (strlit "op_jump",Terminal);
 (strlit "op_jumpi",Terminal);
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
 (strlit "op_swap",Terminal);
 (strlit "op_swapn",Terminal);
 (strlit "op_tload",Terminal);
 (strlit "op_tstore",Terminal)].
Definition install D xs := fold_left (fun D pair=>line D (fst pair) (snd pair)) xs D.
Lemma installation J D xs : sound J D->correct J xs->sound J (install D xs).
Proof.
 intros M H. unfold install. revert D M. induction H;intros D U;[exact U|apply IHForall,line_ok;assumption].
Qed.
Definition combined := install ExpChecked.extended pending.
Lemma dispatch : unit combined FrameCode.op=Some Terminal.
Proof. vm_cast_no_check (eq_refl (Some Terminal)). Qed.
Definition certified (D:grades) := List.filter (fun name=>match D name with
 | Some Charged|Some Terminal=>true|_=>false end) OpIndex.names.
Definition open_set (D:grades) := List.filter (fun name=>match D name with
 | Some Charged|Some Terminal=>false|_=>true end) OpIndex.names.
Lemma counted : (List.length OpIndex.names,List.length (certified ExpChecked.extended),
  open_set ExpChecked.extended)=(87%nat,45%nat,List.map fst pending).
Proof. vm_cast_no_check (eq_refl (87%nat,45%nat,List.map fst pending)). Qed.
Local Opaque combined.
Theorem action_ok J : checks J->correct J OpIndex.basic->correct J pending->
 action J FrameCode.op FrameFields.ready.
Proof.
 intros C M H. assert (B:sound J (install ExpChecked.extended pending)).
 { apply installation;[exact (ExpChecked.checked _ C M)|exact H]. }
 exact (Grade.function _ _ _ (GradeTable.selected _ combined _ _ C B dispatch) (or_introl eq_refl)).
Qed.
Definition ready_guard (Q:World->list Pair->Prop) :=
 FrameVisits.start (with_guard Q) /\ FrameRefund.stable Q /\ Epilogue.rule Q /\
 BasicGas.access Q /\ CoreWrites.allowed Q /\ BasicGas.push_ok Q.
Theorem frames Q : ready_guard Q ->correct (with_guard Q) pending ->
 action (with_guard Q) FrameCode.finish subframe ->
 StageBudget LayerBound.frames (2^77).
Proof.
 intros (I&X&R&A&B&K) H F.
 exact (Epilogue.allowance Q I X R
    (action_ok _ (CoreWrites.checks _ B) (BasicGas.basic _ A B K) H) F).
Qed.
