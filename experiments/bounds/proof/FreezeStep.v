(** Immutable components during native execution. A successful instruction can
    only change memory, registers, PC, skip and the active fetch slot. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.n_bit Require Import words.
From InitE.Target Require Import ReducedTypes ReducedDecode ReducedStateOps
 ReducedMode ReducedUpperJump ReducedRegisterALU ReducedImmediateALU ReducedBranch
 ReducedSetLess ReducedShift ReducedMultiply ReducedDivide ReducedMemory ReducedLoad ReducedStore ReducedSignals
 ReducedStep Configuration StateAgreement ReferenceChoices.
Open Scope N_scope.
From Candidate Require Import Frozen.
Lemma still i s : native64 s -> shell (Run i s)=shell s.
Proof.
 intros M. pose proof (reduced_mode64 s M) as T.
 destruct i as [x|x|x|x|x|x|x|x|x|x|];try destruct x.
 all: repeat match goal with z : (_ * _)%type |- _ => destruct z end.
 all: cbn [Run dfnADD dfnADDI dfnADDIW dfnAND dfnANDI dfnAUIPC dfnBEQ dfnBGE dfnBGEU dfnBLT dfnBLTU dfnBNE dfnDIV dfnDIVU dfnEBREAK dfnECALL dfnFETCH_FAULT dfnFETCH_MISALIGNED dfnJAL dfnJALR dfnLB dfnLBU dfnLD dfnLH dfnLHU dfnLUI dfnLW dfnLWU dfnMUL dfnMULH dfnMULHSU dfnMULHU dfnOR dfnORI dfnREM dfnREMU dfnSB dfnSD dfnSH dfnSLL dfnSLLI dfnSLT dfnSLTI dfnSLTIU dfnSLTU dfnSRA dfnSRAI dfnSRL dfnSRLI dfnSUB dfnSW dfnUnknownInstruction dfnXOR dfnXORI branchOperands].
 all: try unfold branchOperands.
 all: try unfold dfnFETCH_FAULT,dfnFETCH_MISALIGNED,dfnEBREAK,dfnECALL,dfnUnknownInstruction.
 all: repeat (rewrite T;cbn beta iota zeta).
 all: try solve [apply after_reg|apply after_store|apply after_load|reflexivity].
 all: unfold branchTo,signalAddressException,signalException,setTrap.
 all: repeat match goal with |- shell (if ?b then _ else _)=_ => destruct b end.
 all: repeat rewrite after_fetch.
 all: try solve [apply after_reg|apply after_store|apply after_load|reflexivity].
Qed.
Lemma after_step s : riscvOk s=true ->
 shell (riscvNext s)=shell s \/ shell (riscvNext s)=shell (theNone:riscv_state).
Proof.
 intros O. apply validity_native64 in O.
 unfold riscvNext,NextRISCV. destruct (Fetch s) as [x t] eqn:E.
 destruct (fetched _ _ _ O E) as [A B]. cbv zeta.
 set (u:=Run _ t). assert (C:shell u=shell s) by (unfold u;rewrite still by assumption;assumption).
 destruct (negb _);[right;reflexivity|]. destruct (NextFetch u) as [[pc|trap]|].
 - left. change (shell (writeNextFetch None u)=shell s). rewrite after_fetch;assumption.
 - right;reflexivity.
 - left;exact C.
Qed.
