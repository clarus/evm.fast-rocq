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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable.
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

Definition names : list funname := [
 strlit "op_add";
 strlit "op_addmod";
 strlit "op_address";
 strlit "op_and";
 strlit "op_balance";
 strlit "op_basefee";
 strlit "op_blobbasefee";
 strlit "op_blobhash";
 strlit "op_blockhash";
 strlit "op_byte";
 strlit "op_call";
 strlit "op_callcode";
 strlit "op_calldatacopy";
 strlit "op_calldataload";
 strlit "op_calldatasize";
 strlit "op_caller";
 strlit "op_callvalue";
 strlit "op_chainid";
 strlit "op_clz";
 strlit "op_codecopy";
 strlit "op_codesize";
 strlit "op_coinbase";
 strlit "op_create";
 strlit "op_create2";
 strlit "op_delegatecall";
 strlit "op_div";
 strlit "op_dup";
 strlit "op_dupn";
 strlit "op_eq";
 strlit "op_exchange";
 strlit "op_exp";
 strlit "op_extcodecopy";
 strlit "op_extcodehash";
 strlit "op_extcodesize";
 strlit "op_gas";
 strlit "op_gaslimit";
 strlit "op_gasprice";
 strlit "op_gt";
 strlit "op_iszero";
 strlit "op_jump";
 strlit "op_jumpdest";
 strlit "op_jumpi";
 strlit "op_keccak";
 strlit "op_log";
 strlit "op_lt";
 strlit "op_mcopy";
 strlit "op_mload";
 strlit "op_mod";
 strlit "op_msize";
 strlit "op_mstore";
 strlit "op_mstore8";
 strlit "op_mul";
 strlit "op_mulmod";
 strlit "op_not";
 strlit "op_number";
 strlit "op_or";
 strlit "op_origin";
 strlit "op_pc";
 strlit "op_pop";
 strlit "op_prevrandao";
 strlit "op_push";
 strlit "op_return";
 strlit "op_returndatacopy";
 strlit "op_returndatasize";
 strlit "op_revert";
 strlit "op_sar";
 strlit "op_sdiv";
 strlit "op_selfbalance";
 strlit "op_selfdestruct";
 strlit "op_sgt";
 strlit "op_shl";
 strlit "op_shr";
 strlit "op_signextend";
 strlit "op_sload";
 strlit "op_slotnum";
 strlit "op_slt";
 strlit "op_smod";
 strlit "op_sstore";
 strlit "op_staticcall";
 strlit "op_stop";
 strlit "op_sub";
 strlit "op_swap";
 strlit "op_swapn";
 strlit "op_timestamp";
 strlit "op_tload";
 strlit "op_tstore";
 strlit "op_xor"].
Definition encode D name :=match D name with
 | Some Open=>1 | Some Charged=>2 | Some Terminal=>3 | Some Closed=>4 | None=>0 end.
Definition inferred_ops D := let X:=derive D FeeTable.ordering in List.map (encode X) names.
Definition basic := [(strlit "stack_pop",Open); (strlit "pc_add",Open); (strlit "op_stop",Terminal);
 (strlit "stack_push",Open); (charge,Open)].
Definition provisional := Eval vm_compute in inferred_ops (list_of basic).
Set Printing Width 10000.
Eval vm_compute in provisional.
