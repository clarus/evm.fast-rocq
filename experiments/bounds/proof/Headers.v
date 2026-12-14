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
From InitE.Baseline Require Import PackedWordMemory HeaderInstallation BitmapSeparation BootstrapMemory SourceMemoryInstallation.
From InitE.Guest Require Import Basic Bookkeeping.
From Galette.HOL.examples.machine_code.hoare_triple Require Import set_sep.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Candidate Require Import Geometry WordHeap.
From Candidate Require BaseConfig Physical ReadyImage.
Import wordLang (Word).
Local Opaque installedMemory baselineBitmapByteDomain submissionSharedDomain.
From Candidate Require Import BaseConfig AddressView Resident Heap GuestStorage ExactFront.
From Galette.cakeml.compiler.backend Require lab_filter.
Definition cb : word 64 := (n2w nativePc + n2w (LENGTH nativeCode))%w.
Definition entryLab i ms (cfg:lab_to_target.config) ls : Lab :=
 init_defs.make_init BaseConfig.mc (sourceFfi i) bootstrapEndpoint AddressView.contents area submissionSharedDomain
   ms ls (lab_to_target.compile ac) cb 3788 (fun _ => (cfg,[])).
Definition view i ms cfg ls := aligned_state (entryLab i ms cfg ls).
Lemma starts i ms cfg ls : positioned ReadyImage.mapping (view i ms cfg ls).
Proof.
 destruct bootstrap_endpoint_heap_registers as (_&H2&H3&H4).
 split;[exact (f_equal (@Word 64) H2)|]. split;[exact (f_equal (@Word 64) H3)|exact (f_equal (@Word 64) H4)].
Qed.
Lemma physical i ms cfg ls :
 Physical.memory_assumption ReadyImage.mapping Artifacts.bitmaps 0 (view i ms cfg ls).
Proof.
 destruct (starts i ms cfg ls) as (R2&R3&R4).
 exists Geometry.lo, Geometry.mid, Geometry.hi, baseBitmap.
 split;[exact R2|]. split;[exact R3|]. split;[exact R4|].
 split;[exact (installed_source_header_word 0 ltac:(lia))|].
 split.
 - unfold baseBitmap. rewrite baseline_bitmap_end_address.
   exact (installed_source_header_word 1 ltac:(lia)).
 - split.
   + rewrite (proj1 (proj2 original_literal_sizes)). exact (installed_source_header_word 2 ltac:(lia)).
   + split.
     * change (AddressView.contents (Geometry.lo+n2w 3*bytes_in_word)%w = Word cb).
       unfold cb. rewrite (proj1 original_literal_sizes). exact (installed_source_header_word 3 ltac:(lia)).
     * split.
       -- change (AddressView.contents (Geometry.lo+n2w 4*bytes_in_word)%w = Word (cb + n2w 3788)%w).
          unfold cb. rewrite (proj1 original_literal_sizes). exact (installed_source_header_word 4 ltac:(lia)).
       -- split;[reflexivity|]. do 5 (split;[vm_compute;reflexivity|]).
          exact prepared_ranges.
Qed.
Lemma memory i ms cfg ls : memory_ok i (view i ms cfg ls).
Proof.
 split;[exact shared_aligned|].
 split;[exact installed_ordinary_word|].
 split;[intros a _;change (exists v,AddressView.contents a = Word v);eexists;reflexivity|].
 split;[change (big_endian (asmProps.config (target BaseConfig.mc)) = false);rewrite native_config;reflexivity|reflexivity].
Qed.
