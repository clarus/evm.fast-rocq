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
From Candidate Require Import BaseConfig Headers Resident ExactFront InitKnown ReadyRaw ReadyImage ReadyMem GuestStorage.
From Candidate Require Physical Installed InternalSetup.
From Galette.cakeml.compiler.backend Require stack_to_lab.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Candidate Require StackNames.
Definition sections := MAP stack_to_lab.prog_to_section StackNames.renamed.
Definition cfg0 := backend.lab_conf checkpointBackendConfig.
Lemma work i ms :
 Installed.requirements sc data_config mh sp off Artifacts.bitmaps canon
   (view i ms cfg0 sections) saved 0 (quiet cfg0).
Proof.
 split;[right;reflexivity|]. split;[exact (eq_sym labcode)|].
 split;[reflexivity|]. split;[discriminate|]. split;[apply physical|].
 split;[vm_compute;intuition congruence|]. split.
 - change (~ (match asm.link_reg (asmProps.config (target BaseConfig.mc)) with Some n=>n|None=>0 end) IN saved).
   rewrite native_config. exact no_link.
 - split;[reflexivity|]. split.
   + intros k idx n H. apply targetProps.target_io_regs_callee_saved. apply MEM_set,H.
   + split.
     * intros k n H. apply targetProps.target_cc_regs_callee_saved. apply MEM_set,H.
     * split.
       -- intros x H. exact (stack_removeProof.byte_aligned_mod x (or_intror eq_refl) (proj2 H)).
       -- split.
          ++ intros x H. exact (stack_removeProof.byte_aligned_mod x (or_intror eq_refl) (proj2 H)).
          ++ split;[exact static|]. split;[intro n;repeat split;reflexivity|].
             split;[vm_compute;intuition congruence|]. split.
             ** apply EVERY_Forall. repeat constructor; apply bool_decide_spec; unfold saved,BaseConfig.mc; rewrite baselineSubmission_machine_config,<-MEM_set; vm_compute;reflexivity.
             ** 
             split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
             split;[reflexivity|exact bij].
Qed.
Definition base i ms := entryLab i ms cfg0 sections.
Theorem front_end i ms :
 exists (s z:Stack) oracle, WReal.ready_stack i s WordChecked.optimized oracle 92 /\
 fast_pipeline s z /\ image 7313 z /\ FlattenSupport.state_rel z (view i ms cfg0 sections) /\
 loc_to_pc 0 0 (labSem.code (view i ms cfg0 sections)) = Some (labSem.pc (view i ms cfg0 sections)).
Proof.
 pose proof (work i ms) as W.
 pose proof (stack_ready i cfg0 _ saved 0 W (starts _ _ _ _) (Headers.memory _ _ _ _)) as R.
 destruct (InternalSetup.link_initial i _ _ _ _ _ _ W (fun _=>eq_refl) eq_refl R) as (z&Z).
 exists (launch cfg0 (view i ms cfg0 sections) saved 0),z,(word_oracle cfg0). split;[exact R|exact Z].
Qed.
