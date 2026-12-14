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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances DigitMemory .
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable OpIndex ExpChecked BasicGas Epilogue FrameChain FrameRefund FrameVisits CoreWrites DispatchMap JumpSlot JumpCheck PushWorld PushChecked SwapRule SwapLimit SwapNext SwapChecked StackMap LongMod Buffer NoEvmErr PushCode DigitsArea .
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

Definition workspace Q :=forall m f fs,chain m f fs->Q m (f::fs)->ready m->
 exists base,ptr m DigitMemory.ws base /\ Buffer.area base 640 /\ PushCode.excludes (f::fs) base 640 /\
 (forall m1,FrameFields.reg m1=FrameFields.reg m->Buffer.limited base 640 (mem m) (mem m1)->Q m1 (f::fs)).
Lemma effect Q name:workspace Q->NoEvmErr.safe name->LongMod.bounded name->
 specification (with_guard Q) name Open.
Proof.
 intros A B M vs s n r t P (f&fs&C&I&->) R F. pose proof F as (_&_&_&_&_&K).
 destruct r as [[| | | |v|id v|u]|];try contradiction;[|intros ->;exfalso;exact (B _ _ _ _ P F)|exact Logic.I].
 destruct (A _ _ _ C I R) as (base&X&Y&D&U).
 destruct (M base s _ _ _ Y P X F) as [G H].
 assert (Z:FrameFields.reg (image t)=FrameFields.reg (image s)) by exact G.
 destruct (PushWorld.guarded (image s) (image t) _ _ C R
  ltac:(unfold PushWorld.same_key,ptr;rewrite Z;auto) (PushWorld.protect (image s) (image t) _ _ _ D H)) as (C1&R1&T).
 exists (total (image t) (f::fs)). split;[|split;[lia|assumption]].
 exists f,fs;split;[exact C1|split;[exact (U _ Z H)|reflexivity]].
Qed.
Definition list0 :=[(LongMod.divmod,Open);(strlit "u256_addmod",Open);(strlit "u256_mulmod",Open)].
Lemma quiet :List.forallb NoEvmErr.table (List.map fst list0)=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma sound_base Q:workspace Q->correct (with_guard Q) list0.
Proof.
 intros A. pose proof quiet as B. unfold list0 in B;cbn [List.map fst List.forallb] in B.
 apply Bool.andb_true_iff in B as [X B];apply Bool.andb_true_iff in B as [Y B];apply Bool.andb_true_iff in B as [Z _].
 constructor;[exact (effect _ _ A (NoEvmErr.pool _ X) LongMod.divmod_ok)|].
 constructor;[exact (effect _ _ A (NoEvmErr.pool _ Y) LongMod.addmod_ok)|].
 constructor;[exact (effect _ _ A (NoEvmErr.pool _ Z) LongMod.mulmod_ok)|constructor].
Qed.
Definition extended :=derive (install StackMap.extended list0) FeeTable.ordering.
Lemma checked Q:StackMap.stack_guard Q->workspace Q->GradeTable.sound (with_guard Q) extended.
Proof.
 intros A B. apply inferred;[exact (CoreWrites.checks _ (proj1 (proj2 A)))|].
 exact (installation _ _ _ (StackMap.shared _ A) (sound_base _ B)).
Qed.

Definition pending := [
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
 (strlit "op_extcodecopy",Terminal);
 (strlit "op_extcodehash",Terminal);
 (strlit "op_extcodesize",Terminal);
 (strlit "op_keccak",Terminal);
 (strlit "op_log",Terminal);
 (strlit "op_mcopy",Terminal);
 (strlit "op_mload",Terminal);
 (strlit "op_mstore",Terminal);
 (strlit "op_mstore8",Terminal);
 (strlit "op_push",Terminal);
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
Lemma dispatch : unit combined FrameCode.op=Some Terminal.
Proof. vm_cast_no_check (eq_refl (Some Terminal)). Qed.
Lemma counted : (List.length OpIndex.names,List.length (certified extended),
  open_set extended)=(87%nat,56%nat,List.map fst pending).
Proof. vm_cast_no_check (eq_refl (87%nat,56%nat,List.map fst pending)). Qed.
