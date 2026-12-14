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
From InitE.InitE Require Import MachineInterference.
From Candidate Require Import BaseConfig.
Definition shifted (p : word 64) :=
 MAP (fun rec => {| entry_pc := w2n p + entry_pc rec;
                       nbytes := nbytes rec; addr_reg := addr_reg rec; addr_off := addr_off rec;
                       reg := reg rec;
                       exit_pc := w2n p + exit_pc rec |}) baselineMmio.
Lemma entries :
 MAP (fun rec => entry_pc rec) (shifted (n2w nativePc)) =
   DROP 2 (MAP w2n (ffi_entry_pcs mc)).
Proof. unfold mc. rewrite baselineSubmission_entry_pcs. vm_compute;reflexivity. Qed.
Lemma mmios :
 mmio_info mc =
    ZIP (GENLIST (fun index => index + 2) (LENGTH (shifted (n2w nativePc))),
         MAP (fun rec => (nbytes rec, (Addr (addr_reg rec) (n2w (addr_off rec)),
                                       (reg rec, n2w (exit_pc rec: N):word 64)))) (shifted (n2w nativePc))).
Proof. unfold mc. rewrite baselineSubmission_machine_config. vm_compute;reflexivity. Qed.
Lemma names_of : targetSem.ffi_names mc = baselineNames.
Proof. unfold mc. rewrite baselineSubmission_machine_config. reflexivity. Qed.
Lemma subset {A} `{EqDecision A} f (l:list A) : list_subset (FILTER f l) l.
Proof.
 unfold list_subset. apply EVERY_Forall. rewrite Forall_forall. intros x Hx.
 apply filter_In in Hx. apply MEM_In;exact (proj1 Hx).
Qed.
Lemma boundary : mmio_pcs_min_index (targetSem.ffi_names mc) = SOME 2.
Proof. rewrite names_of. exact baseline_mmio_min_index. Qed.
Lemma apart bn : bn < 3788 ->
 ~ MEM (n2w bn + n2w (LENGTH nativeCode) + n2w nativePc)%w (TAKE 2 (ffi_entry_pcs mc)).
Proof.
 intro H. unfold mc. rewrite baselineSubmission_entry_pcs,(proj1 original_literal_sizes).
 rewrite !word_add_n2w. unfold is_true;rewrite MEM_In.
 change (~In (n2w (bn + 979140 + 2147487856):word 64) [n2w 2147487808;n2w 2147487792]).
 intros [A|[A|[]]];apply (f_equal w2n) in A;
 rewrite !w2n_n2w in A;change (dimword 64) with (2^64) in A;
 rewrite !N.mod_small in A by lia;lia.
Qed.
