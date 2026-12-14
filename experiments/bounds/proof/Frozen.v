(** Immutable components during native execution. A successful instruction can
    only change memory, registers, PC, skip and the active fetch slot. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.n_bit Require Import words.
From InitE.Target Require Import ReducedTypes ReducedDecode ReducedStateOps
 ReducedMode ReducedUpperJump ReducedRegisterALU ReducedImmediateALU ReducedBranch
 ReducedSetLess ReducedShift ReducedMultiply ReducedDivide ReducedMemory ReducedLoad ReducedStore ReducedSignals
 ReducedStep Configuration StateAgreement ReferenceChoices.
Open Scope N_scope.
Definition shell (s:riscv_state) :=
 (riscv_state_c_ExitCode s, riscv_state_c_HCSR s,riscv_state_c_MCSR s,
  update (riscv_state_procID s) None (riscv_state_c_NextFetch s),riscv_state_c_SCSR s,
  riscv_state_c_update s,riscv_state_done s,riscv_state_exception s,
  riscv_state_log s,riscv_state_procID s,riscv_state_totalCore s).
Lemma repeated {A B} {d:EqDecision A} x (a b:B) (f:A->B) :
 update x a (update x b f)=update x a f.
Proof.
 apply functional_extensionality. intro y. unfold update. destruct (bool_decide _);reflexivity.
Qed.
Lemma after_fetch x s : shell (writeNextFetch x s)=shell s.
Proof.
 unfold shell;cbn [writeNextFetch riscv_state_c_NextFetch_fupd riscv_state_c_NextFetch
 riscv_state_c_ExitCode riscv_state_c_HCSR riscv_state_c_MCSR riscv_state_c_SCSR
 riscv_state_c_update riscv_state_done riscv_state_exception riscv_state_log riscv_state_procID
 riscv_state_totalCore]. rewrite repeated. reflexivity.
Qed.
Lemma after_reg w d s : shell (writeGPR w d s)=shell s.
Proof. unfold writeGPR. destruct (negb _);reflexivity. Qed.
Lemma after_write a v n s : shell (rawWriteData a v n s)=shell s.
Proof.
 unfold rawWriteData. cbv zeta. destruct (_ =? _);[reflexivity|]. destruct (_ <=? _);reflexivity.
Qed.
Lemma after_store a b d n s : shell (storeAt a b d n s)=shell s.
Proof. unfold storeAt. cbn [translateAddr]. apply after_write. Qed.
Lemma after_load a b d fn s : shell (loadAt a b d fn s)=shell s.
Proof. unfold loadAt. cbn [translateAddr]. apply after_reg. Qed.
Lemma fetched s x t : native64 s -> Fetch s=(x,t) -> shell t=shell s /\ native64 t.
Proof.
 unfold Fetch,translateAddr,rawReadInst. cbv beta iota zeta. intros H E.
 destruct (_ && _)%bool;injection E as J T;subst;split;[reflexivity|exact H|reflexivity|exact H].
Qed.
