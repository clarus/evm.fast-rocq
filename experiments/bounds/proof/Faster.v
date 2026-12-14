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
Definition assembled ps lim m :=
 forall i, declaredGasLimit i <= 200000000 ->
 forall ms, target_state_rel riscvTarget bootstrapEndpoint ms ->
 exists (s z : Stack) oracle (l:Lab) code2 labs t p,
   WReal.ready_stack i s ps oracle lim /\ fast_pipeline s z /\ image m z /\
   narrow code2 /\ no_install code2 /\ labSem.ffi l = sourceFfi i /\
   oracle_tie (machineConfig baselineSubmission) ms l /\
   state_rel (machineConfig baselineSubmission,(code2,(labs,p))) l t ms /\
   FlattenSupport.state_rel z l /\
   loc_to_pc 0 0 (labSem.code l) = Some (pc l).
Definition computed ps :=
 word_to_word.compile (backend.word_to_word_conf CompilerConfig.checkpointBackendConfig)
    CompilerConfig.ac FrontendWords.words = ([], ps).
Definition budget k := 555*(k+1)/2+1.
Theorem connected ps lim m :
 computed ps -> WReal.table_ok ps lim -> assembled ps lim m -> StackBridge m budget.
Proof.
 intros P A I i G o e E C s k R M ms Z.
 destruct (I i G ms Z) as (x&z&oracle&l&code2&labs&t&p&V&B&F&N&D&U&O&Q&Y&H).
 destruct (WReal.first_stack _ _ _ _ _ _ _ _ _ E C R M P A V) as (j&r&v&J&X&T&W).
 assert (Good : r <> Some stackSem.Error).
 { destruct T as [[-> _]|(f&->&_)];discriminate. }
 destruct (fast_transfer x z j r v B X Good) as (n&w&L&Run&Eq).
 destruct (StackLink.finish m z n r w o F Run T) as (Cost&Done).
 exists (stackSem.set_clock n z), w, (labSem.set_clock n l), 0, r, code2, labs,t,p,o.
 split;[exact N|]. split;[exact D|]. split;[change (n <= budget k);unfold budget;lia|].
 split;[exact U|]. split;[exact O|]. split;[apply state_rel_clock;exact Q|].
 split;[exact Cost|]. split;[exact Run|]. split;[apply FlattenSupport.state_rel_with_clock;exact Y|].
 split;[exact H|]. split;[exact Done|]. rewrite Eq,W. apply matchingResult_refl,C.
Qed.
Definition score m b := stack_bound m (budget b).
Theorem finite_if_ready ps lim m b :
 computed ps -> WReal.table_ok ps lim -> assembled ps lim m -> EntryBudget b ->
 Certificate (priced baselineSubmission (score m b)) (finite (score m b)).
Proof.
 intros P A I E. apply (stack_certificate m budget b).
 - unfold budget. intros;lia.
 - exact E.
 - exact (connected _ _ _ P A I).
Qed.

Lemma numeric m b : score m b = 6 * (m+1) * (555*(b+1)/2) + 12*m + 23077.
Proof. unfold score,stack_bound,lab_price,budget. rewrite N.add_sub. ring. Qed.
