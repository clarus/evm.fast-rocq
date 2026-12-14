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
From InitE.Baseline Require Import PackedWordMemory HeaderInstallation BitmapSeparation BootstrapMemory SourceMemoryInstallation.
From InitE.Guest Require Import Basic Bookkeeping.
From Galette.HOL.examples.machine_code.hoare_triple Require Import set_sep.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Candidate Require Import Geometry WordHeap.
From Candidate Require BaseConfig Physical ReadyImage.
Import wordLang (Word).
Local Opaque installedMemory packedWordMemory baselineBitmapByteDomain submissionSharedDomain.
Definition heapRange (a:word 64) := sourceBase <= w2n a < ramEnd.
Definition area := heapRange UNION baselineBitmapByteDomain.
Definition alignedArea := area INTER (fun a:word 64 => byte_aligned a).
Definition heapWords := heapRange INTER (fun a:word 64 => byte_aligned a).
Definition contents := packedWordMemory installedMemory.
Definition baseBitmap : word 64 := n2w (initDataRam+24).
Definition capacity := (w2n (Geometry.hi - Geometry.lo)%w DIV (dimindex 64 DIV 8)).
Lemma aligned_range : heapWords = stack_removeProof.addresses Geometry.lo capacity.
Proof.
 pose proof (aligned_interval_addresses Geometry.lo Geometry.hi (or_intror eq_refl)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as H.
 unfold capacity. rewrite <-H. apply set_ext. intro a.
 change ((sourceBase <= w2n a < ramEnd /\ byte_aligned a) <->
    (Geometry.lo <=+ a /\ a <+ Geometry.hi /\ byte_aligned a)%w).
 rewrite WORD_LS,WORD_LO. change ((sourceBase <= w2n a < ramEnd /\ byte_aligned a) <->
    (sourceBase <= w2n a /\ w2n a < ramEnd /\ byte_aligned a)). tauto.
Qed.
Lemma heap_written : word_list_exists Geometry.lo capacity (fun2set (contents,heapWords)).
Proof.
 rewrite aligned_range. apply stack_removeProof.word_list_exists_addresses.
 split;[vm_compute;intuition congruence|right;reflexivity].
Qed.
Theorem prepared_ranges :
 STAR (STAR (word_list baseBitmap (MAP (@Word 64) Artifacts.bitmaps))
    (word_list_exists (baseBitmap + bytes_in_word * n2w (LENGTH Artifacts.bitmaps))%w 0))
   (word_list_exists Geometry.lo capacity) (fun2set (contents,alignedArea)).
Proof.
 replace alignedArea with (((fun a:word 64 => byte_aligned a) INTER baselineBitmapByteDomain) UNION heapWords).
 2: { apply set_ext;intro a; split.
   - intros [[H B]|[B H]];[exact (conj (or_intror B) H)|exact (conj (or_introl B) H)].
   - intros [[B|B] H];[exact (or_intror (conj B H))|exact (or_introl (conj H B))]. }
 apply STAR_same_memory;[exact baseline_bitmap_installed_separation|exact heap_written|].
 apply (proj2 (DISJOINT_iff _ _)).
 pose proof (proj1 (DISJOINT_iff _ _) baseline_bitmap_heap_stack_disjoint) as H.
 intros a [[_ A] [B _]]. exact (H a (conj B A)).
Qed.
Lemma shared_aligned :
 (submissionSharedDomain INTER (fun a:word 64 => byte_aligned a)) = sharedDomain.
Proof.
 apply set_ext;intro a. change (submissionSharedDomain a /\ aligned 3 a = true <-> aligned 3 a = true /\ submissionSharedDomain a). tauto.
Qed.
