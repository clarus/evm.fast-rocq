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

(** Interface for the missing part of the compilation proof. No Lab
    clock, code image, or simulation witness is taken as input to the
    challenge. Each of them must be produced for every covered run. *)
Definition LabBridge (L : N -> N) :=
 forall i, declaredGasLimit i <= 200000000 ->
 forall out events, sourceBehaviour i = Terminate out events -> coveredOutcome out ->
 forall s k, ready i s -> Minimal s entryName k out events ->
 forall ms, target_state_rel riscvTarget bootstrapEndpoint ms ->
 exists (start finish : labSem.state 64 config HostMemory) code2 labs t p result,
  narrow code2 /\ no_install code2 /\ clock start <= L k /\
  labSem.ffi start = sourceFfi i /\
  oracle_tie (machineConfig baselineSubmission) ms start /\
  state_rel (machineConfig baselineSubmission, (code2,(labs,p))) start t ms /\
  labSem.evaluate start = (Halt result,finish) /\
  matchingResult i out events result (io_events (labSem.ffi finish)).

Theorem through_lab L b :
 (forall k, k <= b -> L k <= L b) ->
 EntryBudget b -> LabBridge L -> NativeBudget (6*L b).
Proof.
 intros M A B i G o e E C ms R.
 destruct (source_witness _ _ _ E) as (s&k&S&_&K).
 specialize (M _ (A i G s S k o e C K)).
 destruct (B i G o e E C s k S K ms R) as
  (u&v&code2&labs&t&p&result&N&I&Lk&F&O&T&Y&H).
 destruct (lab_to_riscv _ _ _ _ _ _ _ _ _ N I O Y T) as (post&P).
 exists (6*clock u). split; [lia|]. exists result,post,(labSem.ffi v).
 rewrite F in P. split;assumption.
Qed.
Theorem layered_certificate L b :
 (forall k, k <= b -> L k <= L b) ->
 EntryBudget b -> LabBridge L ->
 Certificate (priced baselineSubmission (23077+6*L b)) (finite (23077+6*L b)).
Proof. intros M A B. exact (from_native _ (through_lab _ _ M A B)). Qed.

(** Numerical comparison with the reference arithmetic. *)
Definition referenceSource : N := 171504882327449394932453567860.
Definition referenceK : N := 4742878338226802743171638543342138896.
Definition envelope (b : N) :=
 (7313+3)*(2*((4+1)*((61+2)*(b+1)+3))+1)+2*7313.
Definition benchmark (b : N) := 23077+6*envelope b+7.
Lemma expansion b : benchmark b = 27654480*b + 29126096.
Proof. unfold benchmark,envelope;lia. Qed.
Lemma reference_value : benchmark referenceSource = referenceK.
Proof. reflexivity. Qed.
Lemma lower_target b : benchmark b < referenceK <-> b < referenceSource.
Proof. rewrite <- reference_value,!expansion;lia. Qed.
Theorem target_if :
 EntryBudget referenceSource -> LabBridge envelope ->
 exists k, k < referenceK /\
 Certificate (priced baselineSubmission k) (finite k).
Proof.
 intros A B. exists (23077+6*envelope referenceSource). split.
 - rewrite <- reference_value. unfold benchmark. lia.
 - apply layered_certificate; [unfold envelope; intros;lia|exact A|exact B].
Qed.
Print Assumptions layered_certificate.
