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
From Candidate Require Import BaseConfig Device Headers Resident Whole TargetConditions AddressView LabSize.
From Galette.cakeml.compiler.backend Require Import lab_filter.
From InitE.Baseline Require GoodInitState.
From Candidate Require Import BeforeFilter.
From Candidate Require AtMachine.
Local Opaque translated BaseConfig.mc nativeCode basic.state_rel.
Lemma original_pc (l:Lab) : loc_to_pc 0 0 (labSem.code (aligned_state l)) = Some (pc (aligned_state l)) ->
 loc_to_pc 0 0 (labSem.code l) = Some (pc l).
Proof. exact (fun h => h). Qed.
From Candidate Require Import TariffResident.
From Candidate Require TariffWhole.
Theorem configured_image image labs :
 remove_labels 5 ac 0 LN (find_ffi_names translated) translated = Some (image,labs) ->
 narrow image -> no_install image -> prog_to_bytes image = nativeCode ->
 get_shmem_info image 0 [] [] = (DROP 2 baselineNames,baselineMmio) ->
 aligned_guest.
Proof.
 intros R A N B D i G ms M.
 destruct (TariffWhole.front_end i ms) as (s&z&oracle&V&F&Z&Y&H).
 exists s,z,oracle,(base i ms),(native i ms),image,labs,bootstrapEndpoint,(n2w nativePc).
 split;[exact V|]. split;[exact F|]. split;[exact Z|]. split;[exact A|].
 split;[exact N|]. split;[reflexivity|]. split;[exact (tied _ _)|].
 split;[exact (AtMachine.initial i ms image labs M R B D)|].
 split;[exact (preserves _ _)|]. split;[rewrite aligned_start;exact Y|]. apply original_pc; rewrite aligned_start;exact H.
Qed.
