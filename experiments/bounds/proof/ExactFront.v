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
Definition Stack := stackSem.state 64 config HostMemory.
Definition Lab := labSem.state 64 config HostMemory.
Definition entry_call n : stackLang.prog 64 := stackLang.Call None (inl n) None.
Definition exit_code m n (s0 : Stack) :=
 forall s : Stack, subspt (stackSem.code s0) (stackSem.code s) /\
 stackSem.clock s <> 0 /\ Fits m (stackSem.code s) ->
 exists t, stackSem.evaluate (entry_call n,s) =
 (Some (stackSem.Halt (wordLang.Word (n2w 0))), t) /\
 stackSem.ffi t = stackSem.ffi s /\ stackSem.clock t = stackSem.clock s - 1 /\
 Fits m (stackSem.code t).
Definition stack_out m (s : Stack) res o :=
 (exists w : word 64, res = Some (stackSem.Halt (wordLang.Word w)) /\
      o = if bool_decide (w = n2w 0) then Success else Resource_limit_hit) \/
 (exists f, res = Some (stackSem.FinalFFI f) /\ o = FFI_outcome f) \/
 (exists n, res = Some (stackSem.Result (wordLang.Loc n 0)) /\ o = Success /\ exit_code m n s).
Definition lab_price m w := (m+1)*(w-1) + 2*m.
Theorem run_stack m start (s u : Stack) (l : Lab) res o :
 Fits m (stackSem.code u) ->
 stackSem.evaluate (entry_call start,s) = (res,u) ->
 FlattenSupport.state_rel s l ->
 loc_to_pc start 0 (labSem.code l) = Some (pc l) ->
 stack_out m s res o ->
 exists k v, k <= lab_price m (stackSem.clock s) /\
 labSem.evaluate (labSem.set_clock k l) = (Halt o,v) /\ labSem.ffi v = stackSem.ffi u.
Proof.
 intros M E S P Z.
 assert (N : res <> Some stackSem.Error).
 { destruct Z as [(w&->&_)|[(f&->&_)|(n&->&_)]]; discriminate. }
 destruct (ExactFlatStart.flatten_call_cost m start s res u l M)
   as (k&r&v&B&G&F&W&R&T&_).
 - split;[exact E|]. split;[exact S|]. split;[exact P|]. split;[exact N|].
   intro. destruct Z as [(w&->&_)|[(f&->&_)|(n&->&_&C)]].
   + left; exists w;reflexivity.
   + right;left;exists f;reflexivity.
   + right;right;exists n;split;[reflexivity|exact C].
 - exists (clock l-1+k),v. split;[exact B|]. split;[|exact T].
   rewrite G. f_equal.
   destruct Z as [(w&H&->)|[(f&H&->)|(n&H&->&C)]].
   + rewrite (W _ H). destruct (bool_decide _);reflexivity.
   + exact (F _ H).
   + exact (R _ H).
Qed.
Definition StackBridge m (W : N -> N) :=
 forall i, declaredGasLimit i <= 200000000 ->
 forall out events, sourceBehaviour i = Terminate out events -> coveredOutcome out ->
 forall s k, ready i s -> Minimal s entryName k out events ->
 forall ms, target_state_rel riscvTarget bootstrapEndpoint ms ->
 exists (start finish : Stack) (l : Lab) num res code2 labs t p result,
  narrow code2 /\ no_install code2 /\ stackSem.clock start <= W k /\
  labSem.ffi l = sourceFfi i /\
  oracle_tie (machineConfig baselineSubmission) ms l /\
  state_rel (machineConfig baselineSubmission, (code2,(labs,p))) l t ms /\
  Fits m (stackSem.code finish) /\
  stackSem.evaluate (entry_call num,start) = (res,finish) /\
  FlattenSupport.state_rel start l /\
  loc_to_pc num 0 (labSem.code l) = Some (pc l) /\
  stack_out m start res result /\
  matchingResult i out events result (io_events (stackSem.ffi finish)).
Theorem through_stack m W : StackBridge m W -> LabBridge (fun k => lab_price m (W k)).
Proof.
 intros H i G o e E C s k S K ms Z.
 destruct (H _ G _ _ E C _ _ S K _ Z) as
  (x&y&l&num&res&code2&labs&t&p&result&N&I&A&U&O&B&M&X&D&P&T&J).
 destruct (run_stack _ _ _ _ _ _ _ M X D P T) as (n&v&L&R&F).
 exists (labSem.set_clock n l),v,code2,labs,t,p,result.
 split; [exact N|]. split; [exact I|]. split.
 - cbn [clock labSem.set_clock]. unfold lab_price in *. nia.
 - split;[exact U|]. split;[exact O|]. split;[apply state_rel_clock;exact B|].
   split;[exact R|rewrite F;exact J].
Qed.
Definition stack_bound m w := 23077+6*lab_price m w.
Theorem stack_certificate m W b :
 (forall k, k <= b -> W k <= W b) -> EntryBudget b -> StackBridge m W ->
 Certificate (priced baselineSubmission (stack_bound m (W b))) (finite (stack_bound m (W b))).
Proof.
 intros H A B. apply (layered_certificate (fun x => lab_price m (W x)) b).
 - intros k L; specialize (H k L). unfold lab_price;nia.
 - exact A.
 - exact (through_stack _ _ B).
Qed.
Definition middle b := 2*((4+1)*((61+2)*(b+1)+3))+1.
Theorem target_stack :
 EntryBudget referenceSource -> StackBridge 7313 middle ->
 exists k, k < referenceK /\ Certificate (priced baselineSubmission k) (finite k).
Proof.
 intros B H. exists (stack_bound 7313 (middle referenceSource)). split.
 - reflexivity.
 - apply stack_certificate;[unfold middle;intros;lia|exact B|exact H].
Qed.
Print Assumptions stack_certificate.
