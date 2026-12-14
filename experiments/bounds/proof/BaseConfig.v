From Galette Require Import Base Classical.
From Stdlib Require Import Setoid.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.num.extra_theories Require Import bit.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.relation Require Import relation.
From Galette.HOL.src.finite_maps Require Import alist sptree.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.semantics.proofs Require Import evaluateProps.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmSem asmProps.
From Galette.cakeml.compiler.backend Require Import labLang lab_to_target.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.semantics Require wordSem backendProps.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem targetProps.
From Galette.cakeml.compiler.backend.semantics Require Import labSem labProps.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require Import
  basic bytes inst compile_lemmas rl_syntax rl_invariants rl_nop rl_labels rl_compute rl_remove
  code_props pos_props shmem cc_setup cc_asm cc_jump cc_ffi cc_install cc_share.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
  mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.
From InitE.Target Require Import ReducedTypes Configuration ReducedEncoderCases.
From InitE.InitE Require Import SubmissionModel.
From Candidate Require Import Padding LabProof Width.
Open Scope N_scope.

From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics Observations Challenge NatE.
From InitE.Baseline Require Import Submission BootstrapCopyChecked.
From Candidate Require Import Finite Compose Tight LabRisc.
Local Opaque baselineSubmission bootstrapEndpoint.

From Galette.cakeml.compiler.backend Require stackLang.
From Galette.cakeml.compiler.backend.semantics Require stackSem.
From Candidate Require Import ExactStackPrice EndToEnd.
From Candidate Require FlattenSupport ExactFlatStart.

From Galette.cakeml.compiler.backend Require backend word_to_word.
From InitE.Compilation Require CompilerConfig FrontendWords.
From Candidate Require Import ExactFront StackLink.
From Candidate Require WReal WLink.

From Candidate Require Import RawBarPrice.
From Galette.cakeml.compiler.backend.proofs Require lab_filterProof.
From Candidate Require Import InternalSetup CertifiedPrice.
From Candidate Require Faster WordChecked.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require Import init_defs init_state_rel.
From InitE.Baseline Require Import Metadata Artifacts SubmissionFacts BootstrapInstalledMemory ArtifactFacts.
From InitE.InitE Require Import MachineInitialization BaselineArtifactLayout Parameters.
From InitE.Target Require Import TargetProperties.
From InitE.Compilation Require Import CompilerConfig.
Local Opaque nativeCode.
Definition mc := machineConfig baselineSubmission.
Lemma native_config : asmProps.config (target mc) = ac.
Proof. unfold mc. rewrite baselineSubmission_machine_config. reflexivity. Qed.
Lemma target_is : target mc = riscvTarget.
Proof. unfold mc. rewrite baselineSubmission_machine_config. reflexivity. Qed.
Lemma correct pc program shared names first extra :
 init_defs.mc_conf_ok (challengeMachineConfig pc program shared names first extra).
Proof.
 unfold init_defs.mc_conf_ok.
 split; [vm_compute; auto|].
 split; [exact reduced_riscv_encoder_correct|].
 do 5 (split; [vm_compute; reflexivity|]).
 exact (proj1 reduced_target_ok).
Qed.
Theorem configured : mc_conf_ok mc.
Proof. unfold mc. rewrite baselineSubmission_machine_config;apply correct. Qed.
Lemma concrete_pc ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
 get_pc (target mc) ms = n2w nativePc.
Proof. intros (_&H&_). rewrite target_is,H. exact bootstrap_endpoint_pc. Qed.
From Candidate Require ReadyImage InitKnown.
From Galette.cakeml.compiler.backend Require stack_names.
Definition saved := set (callee_saved_regs mc).
Lemma saved_names :
 EVERY (fun r => bool_decide (stack_names.find_name ReadyImage.mapping (r+InitKnown.sp-2) IN saved)) [2;3;4].
Proof.
 apply EVERY_Forall. repeat constructor; apply bool_decide_spec; unfold saved,mc; rewrite baselineSubmission_machine_config,<-MEM_set; vm_compute;reflexivity.
Qed.
Lemma no_link : ~ 1 IN saved.
Proof.
 unfold saved,mc. rewrite baselineSubmission_machine_config. rewrite <-MEM_set. vm_compute;congruence.
Qed.
