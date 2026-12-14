(** Actual finite bootstrap trace with FFI guards at every executed edge. *)
From Galette Require Import Base.
From Stdlib Require Import NArith Lia.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.list.src.list Require Import list_to_set.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.relation Require Import relation.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmSem asmProps.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem targetProps.
From Galette.cakeml.semantics.ffi Require Import ffi.
From InitE.Guest Require Import Basic.
From InitE.InitE Require Import Parameters SubmissionModel BaselineArtifactLayout.
From InitE.Target Require Import ReducedTypes Configuration.
From InitE.Baseline Require Import Metadata Submission SubmissionFacts BootstrapMemory BootstrapProgram BootstrapPrefix BootstrapSteps BootstrapCopyLoop BootstrapCopyInvariant BootstrapCopyChecked BootstrapCodeFacts BootstrapTail BootstrapEvaluator BootstrapInitialRelation BootstrapComposition.
Open Scope N_scope.
From InitE.Baseline Require Import BootstrapFfiTrace.
From InitE.Target Require Import TargetProperties.
From Candidate Require Import Lift Cases.

Definition weight (i : asm.asm 64) := LENGTH (riscv_target.riscv_ast i).
Lemma cost_correct : cost_encoder weight riscvTarget.
Proof.
 split; [exact reduced_target_ok|].
 intros s i s' ms [Hs Hr]. exact (Cases.sim_all s i s' ms Hs Hr).
Qed.

Fixpoint price (xs : list (asm.asm 64)) : N :=
 match xs with [] => 0 | i::xs' => weight i + price xs' end.
Lemma prices : price prefixCode = 6 /\ price copyLoopCode = 5 /\ price tailCode = 41.
Proof. vm_compute; repeat split; reflexivity. Qed.

Local Opaque after copyState copyIteration.
Section Chain.
Context {F : Type} (io : ffi_state F).
Let mc := machineConfig baselineSubmission.
Definition PathBound (b : N) (s t : asm_state 64) :=
 forall ms, prog_addresses mc = mem_domain s -> target_state_rel riscvTarget s ms ->
 exists n ms', n <= b /\ ClockShift mc io n ms ms' /\
 target_state_rel riscvTarget t ms' /\ prog_addresses mc = mem_domain t.

Lemma empty_path s : PathBound 0 s s.
Proof.
 intros ms Hd Hr; exists 0,ms; split; [lia|].
 split; [apply clock_shift_reflexive|auto].
Qed.
Lemma compose_path s u t b c :
 PathBound b s u -> PathBound c u t -> PathBound (b+c) s t.
Proof.
 intros H G ms Hd Hr.
 destruct (H ms Hd Hr) as (n&m&Hn&Hshift&Hrel&Hdom).
 destruct (G m Hdom Hrel) as (l&m'&Hl&Hshift'&Hrel'&Hdom').
 exists (l+n),m'; split; [lia|]. split; [eapply clock_shift_compose; eassumption|auto].
Qed.
Lemma guarded_path xs s : Checked xs s -> SafeCode xs s ->
 PathBound (price xs) s (runCode xs s).
Proof.
 revert s; induction xs as [|i rest IH]; intros s Hc Hs; cbn [price runCode].
 - apply empty_path.
 - destruct Hc as [Hi Hc]; destruct Hs as [Hg Hs].
   eapply compose_path with (u:=after s i); [|apply IH; assumption].
   intros ms Hd Hr.
   destruct (cost_eval_step weight mc s ms io i) as (n&m&Hshift&Hrel&Hpos&Hle).
   + split; [exact cost_correct|]. split; [exact Hd|].
     split; [apply bootstrap_range_ffi; exact Hg|].
     split; [apply identity_interference_ok|]. split; assumption.
   + exists n,m; split; [exact Hle|]. split.
     * intro k; rewrite Hshift,identity_interference_shift by exact baseline_machine_identity; reflexivity.
     * split; [exact Hrel|]. rewrite tail_after_mem_domain. exact Hd.
Qed.

Lemma copy_bound k : k <= 4606 -> PathBound (5*k) copyEntryAsm (copyState k).
Proof.
 induction k using N.peano_ind; intro Hk.
 - rewrite copy_state_zero; apply empty_path.
 - replace (5*N.succ k) with (5*k+5) by lia.
   eapply compose_path with (u:=copyState k); [apply IHk; lia|].
   rewrite copy_state_successor,copy_iteration_run.
   change (PathBound (price copyLoopCode) (copyState k) (runCode copyLoopCode (copyState k))).
   apply guarded_path.
   + apply copy_body_state_checked; lia.
   + apply copy_safe_code with (k:=k); [lia|apply copy_control_all; lia].
Qed.
Lemma boot_bound : PathBound 23077 initialAsm bootstrapEndpoint.
Proof.
 change (PathBound (price prefixCode + (5*4606+price tailCode)) initialAsm bootstrapEndpoint).
 eapply compose_path with (u:=copyEntryAsm).
 - rewrite <- prefix_endpoint; apply guarded_path.
   + exact prefix_checked.
   + apply prefix_safe_code; reflexivity.
 - eapply compose_path with (u:=copyState 4606).
   + apply copy_bound; lia.
   + unfold bootstrapEndpoint; apply guarded_path.
     * apply tail_checked.
       -- exact (copy_pc 4606 (copyState 4606) (copy_control_all 4606 ltac:(lia))).
       -- exact (copy_endian 4606 (copyState 4606) (copy_control_all 4606 ltac:(lia))).
       -- exact (copy_domain 4606 (copyState 4606) (copy_control_all 4606 ltac:(lia))).
       -- exact (copy_link 4606 (copyState 4606) (copy_control_all 4606 ltac:(lia))).
       -- exact (copy_alignment 4606 (copyState 4606) (copy_control_all 4606 ltac:(lia))).
       -- exact (copy_failed 4606 (copyState 4606) (copy_control_all 4606 ltac:(lia))).
       -- apply copy_control_code with (k:=4606); [lia|apply copy_bytes_all; lia].
     * apply tail_safe_code; exact (copy_pc 4606 (copyState 4606) (copy_control_all 4606 ltac:(lia))).
Qed.
End Chain.
Theorem bootstrap_steps {F} input (io : ffi_state F) :
 exists n ms, n <= 23077 /\
 ClockShift (machineConfig baselineSubmission) io n (initialState baselineSubmission input) ms /\
 target_state_rel riscvTarget bootstrapEndpoint ms /\
 prog_addresses (machineConfig baselineSubmission) = mem_domain bootstrapEndpoint.
Proof.
 exact (boot_bound io _ baseline_machine_domain (baseline_initial_relation input)).
Qed.
Print Assumptions bootstrap_steps.
