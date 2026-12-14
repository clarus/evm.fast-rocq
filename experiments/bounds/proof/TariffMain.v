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
From Candidate Require Import Closure.
From Candidate Require Boot.
From Candidate Require Roll Labels FeeTable Tour VisitProof.
Local Opaque baselineSubmission bootstrapEndpoint.
From Candidate Require Import TariffResident TariffClosure.
From Candidate Require TariffFront.
Lemma numeric b : adjusted b = 6 * 3808 * (555*(b+1)/2) + 12*(3807+3757) + 23077.
Proof. unfold adjusted,TariffFront.lab_price,Faster.budget. lia. Qed.
Definition targetBudget := 748050309483875063588531579373.
Lemma crosses b : adjusted b < referenceK <-> b <= targetBudget.
Proof. rewrite numeric. unfold targetBudget,referenceK. lia. Qed.
Definition comparisonK := 1087395835518373947678134005380557941.
Lemma strict : 1000*comparisonK < 230*referenceK.
Proof. reflexivity. Qed.
Theorem comparison : EntryBudget referenceSource ->
 Certificate (priced baselineSubmission comparisonK) (finite comparisonK).
Proof. exact (TariffClosure.complete referenceSource). Qed.
Theorem count_78 : Labels.CountBound (2^78) ->
 Certificate (priced baselineSubmission 2619990546624505168908850139003114485)
             (finite 2619990546624505168908850139003114485).
Proof. intro H. exact (TariffClosure.complete _ (Labels.entries _ H)). Qed.
Theorem pointwise i o e :
 declaredGasLimit i <= 200000000 ->
 sourceBehaviour i = Terminate o e -> coveredOutcome o ->
 forall s k, ready i s -> Minimal s entryName k o e ->
 Within (finite (adjusted k)) (matchingExecutionAt baselineSubmission i o e).
Proof.
 intros Gas E C s k R M.
 destruct (Boot.bootstrap_steps i (sourceFfi i)) as (c&ms&Hc&Hs&Hr&_).
 destruct (TariffResident.transfer_all TariffClosure.setup i Gas o e E C s k R M ms Hr)
   as (u&v&code2&labs&t&p&result&N&I&Lk&F&O&T&Y&H).
 destruct (lab_to_riscv _ _ _ _ _ _ _ _ _ N I O Y T) as (post&P).
 exists (6*clock u+c). split.
 - change (6*clock u+c <= 23077+6*TariffFront.lab_price 3807 (Faster.budget k)). lia.
 - exists result,post,(labSem.ffi v). split;[|exact H].
   rewrite F in P. exact (eq_trans (Hs _) P).
Qed.
Theorem in_terms_of_loops i o e :
 declaredGasLimit i <= 200000000 ->
 sourceBehaviour i = Terminate o e -> coveredOutcome o ->
 exists s k, ready i s /\ Minimal s entryName k o e /\
 exists d, forall n, (d<=n)%nat ->
 Within (finite (adjusted (1374869 + Tour.total FeeTable.rates (Roll.turns s k n))))
   (matchingExecutionAt baselineSubmission i o e).
Proof.
 intros Gas E C. destruct (source_witness _ _ _ E) as (s&k&R&_&M).
 exists s,k. split;[exact R|]. split;[exact M|].
 destruct (pointwise i o e Gas E C s k R M) as (steps&L&P).
 destruct (Roll.minimal_charge _ _ _ _ _ R M) as (d&A).
 exists d. intros n N. exists steps;split;[|exact P].
 specialize (A n N). change FeeTable.initial with 1374869 in A.
 cbn [Allows] in *. rewrite numeric.
 rewrite numeric in L. lia.
Qed.
