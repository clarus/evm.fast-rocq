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
Lemma discard_skips (s t:Lab) k o u :
 lab_filterProof.state_rel s t ->
 labSem.evaluate (labSem.set_clock k t) = (Halt o,u) ->
 exists v, labSem.evaluate (labSem.set_clock k s) = (Halt o,v) /\ labSem.ffi v = labSem.ffi u.
Proof.
 intros [(c&->&Hc) Hf] E.
 match goal with |- exists v, labSem.evaluate ?S = _ /\ _ =>
  destruct (labSem.evaluate S) as [r s'] eqn:Ev;
  assert (HR : lab_filterProof.state_rel S (labSem.set_clock k t))
 end.
 { split; [|exact Hf]. exists c. split;[apply labProps.state_eq_intro; reflexivity|exact Hc]. }
 destruct (lab_filterProof.filter_correct _ (labSem.set_clock k t) r s' (conj Ev (conj HR Hf))) as (j&v&Q&U).
 change (labSem.evaluate (labSem.set_clock (k+j) t) = (r,v)) in Q.
 destruct (lab_filterProof.evaluate_clock_mono t k (k+j) _ _ E ltac:(discriminate) ltac:(lia)) as (w&D&F).
 rewrite Q in D. injection D as -> ->. exists s'. split;[reflexivity|congruence].
Qed.
Definition installed_guest :=
 forall i, declaredGasLimit i <= 200000000 ->
 forall ms, target_state_rel riscvTarget bootstrapEndpoint ms ->
 exists (s z : Stack) oracle (bare l : Lab) code2 labs t p,
   WReal.ready_stack i s WordChecked.optimized oracle 92 /\ fast_pipeline s z /\ image 7313 z /\
   narrow code2 /\ no_install code2 /\ labSem.ffi l = sourceFfi i /\
   oracle_tie (machineConfig baselineSubmission) ms l /\
   state_rel (machineConfig baselineSubmission,(code2,(labs,p))) l t ms /\
   lab_filterProof.state_rel l bare /\
   FlattenSupport.state_rel z bare /\
   loc_to_pc 0 0 (labSem.code bare) = Some (pc bare).
From Candidate Require WTarget.
Theorem transfer : installed_guest -> LabBridge (fun k => lab_price 7313 (Faster.budget k)).
Proof.
 intros I i G o e E C s k R M ms Z.
 destruct (I i G ms Z) as (x&z&oracle&b&l&code2&labs&t&p&V&B&F&N&D&U&O&Q&Filter&Y&H).
 destruct (WReal.first_stack _ _ _ _ _ _ _ _ _ E C R M WordChecked.word_pipeline_eq WTarget.checked_table V)
   as (j&r&v&J&X&T&W).
 assert (Good : r <> Some stackSem.Error).
 { destruct T as [[-> _]|(f&->&_)];discriminate. }
 destruct (fast_transfer x z j r v B X Good) as (n&w&L&Run&Eq).
 destruct (StackLink.finish 7313 z n r w o F Run T) as (Cost&Done).
 destruct (run_stack 7313 0 (stackSem.set_clock n z) w (labSem.set_clock n b) r o Cost Run
    (FlattenSupport.state_rel_with_clock _ _ _ Y) H Done) as (q&u&A&P&FF).
 change (labSem.evaluate (labSem.set_clock q b) = (Halt o,u)) in P.
 destruct (discard_skips _ _ _ _ _ Filter P) as (v2&Pa&Fa).
 exists (labSem.set_clock q l),v2,code2,labs,t,p,o.
 split;[exact N|]. split;[exact D|]. split.
 - change (q <= lab_price 7313 (Faster.budget k)).
   change (q <= lab_price 7313 n) in A. unfold lab_price,Faster.budget in *. lia.
 - split;[exact U|]. split;[exact O|]. split;[apply state_rel_clock;exact Q|].
   split;[exact Pa|]. rewrite Fa,FF,Eq,W. apply matchingResult_refl,C.
Qed.
Theorem conditional b : installed_guest -> EntryBudget b ->
 Certificate (priced baselineSubmission (price b)) (finite (price b)).
Proof.
 intros I B. apply (layered_certificate (fun k => lab_price 7313 (Faster.budget k)) b).
 - unfold lab_price,Faster.budget. intros;lia.
 - exact B.
 - exact (transfer I).
Qed.
