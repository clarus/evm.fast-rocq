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
From Candidate Require Import Finish.
From Candidate Require Import Resident TariffFront.
From Candidate Require TariffLink.
From Candidate Require Import TariffResident TariffClosure.
From Candidate Require SlimTarget SlimReal Labels Boot.
Definition budget k := 222*(k+1)+1.
Theorem transfer_all : aligned_guest -> LabBridge (fun k => lab_price 3807 (budget k)).
Proof.
 intros I i G o e E C s k R M ms Z.
 destruct (I i G ms Z) as (x&z&oracle&b&l&code2&labs&t&p&V&B&F&N&D&U&O&Q&Filter&Y&H).
 destruct (SlimReal.first_stack _ _ _ _ _ _ _ _ _ E C R M WordChecked.word_pipeline_eq SlimTarget.checked_table V)
   as (j&r&v&J&X&T&W).
 assert (Good : r <> Some stackSem.Error).
 { destruct T as [[-> _]|(f&->&_)];discriminate. }
 destruct (fast_transfer x z j r v B X Good) as (n&w&L&Run&Eq).
 destruct (TariffLink.finish 3807 z n r w o F Run T) as (Cost&Done).
 destruct (run_stack 3807 0 (stackSem.set_clock n z) w (labSem.set_clock n (aligned_state b)) r o Cost Run
    (FlattenSupport.state_rel_with_clock _ _ _ Y) H Done) as (q&u&A&P&FF).
 change (labSem.evaluate (labSem.set_clock q (aligned_state b)) = (Halt o,u)) in P.
 destruct (with_domains _ _ _ _ P) as (uu&Pu&Fu).
 destruct (discard_skips _ _ _ _ _ Filter Pu) as (v2&Pa&Fa).
 exists (labSem.set_clock q l),v2,code2,labs,t,p,o.
 split;[exact N|]. split;[exact D|]. split.
 - change (q <= lab_price 3807 (budget k)).
   change (q <= lab_price 3807 n) in A. unfold lab_price,budget in *. lia.
 - split;[exact U|]. split;[exact O|]. split;[apply state_rel_clock;exact Q|].
   split;[exact Pa|]. rewrite Fa,Fu,FF,Eq,W. apply matchingResult_refl,C.
Qed.
Definition price4 b := 23077 + 6*TariffFront.lab_price 3807 (budget b).
Theorem aligned_certificate b : aligned_guest -> EntryBudget b ->
 Certificate (priced baselineSubmission (price4 b)) (finite (price4 b)).
Proof.
 intros I B. apply (layered_certificate (fun k => lab_price 3807 (budget k)) b).
 - unfold lab_price,budget. intros;lia.
 - exact B.
 - exact (transfer_all I).
Qed.

Theorem complete b : EntryBudget b ->
 Certificate (priced baselineSubmission (price4 b)) (finite (price4 b)).
Proof. exact (aligned_certificate b TariffClosure.setup). Qed.
Lemma linear b : price4 b=5072256*b+5186101.
Proof. unfold price4,lab_price,budget. lia. Qed.
Definition cutoff4 := 935062886854843829485664474217.
Theorem crosses b : price4 b < referenceK <-> b<=cutoff4.
Proof. rewrite linear. unfold cutoff4,referenceK. lia. Qed.
Theorem compare : EntryBudget referenceSource ->
 Certificate (priced baselineSubmission 869916668414699158142507204304478261)
 (finite 869916668414699158142507204304478261).
Proof. exact (complete referenceSource). Qed.
Theorem allows_79 : Labels.CountBound (2^79) ->
 Certificate (priced baselineSubmission 4191984874599208270254153248712308149)
 (finite 4191984874599208270254153248712308149).
Proof. intro H. exact (complete _ (Labels.entries _ H)). Qed.
Theorem pointwise i o e :
 declaredGasLimit i <= 200000000 ->
 sourceBehaviour i = Terminate o e -> coveredOutcome o ->
 forall s k, ready i s -> Minimal s entryName k o e ->
 Within (finite (price4 k)) (matchingExecutionAt baselineSubmission i o e).
Proof.
 intros Gas E C s k R M.
 destruct (Boot.bootstrap_steps i (sourceFfi i)) as (c&ms&Hc&Hs&Hr&_).
 destruct (transfer_all TariffClosure.setup i Gas o e E C s k R M ms Hr)
   as (u&v&code2&labs&t&p&result&N&I&Lk&F&O&T&Y&H).
 destruct (lab_to_riscv _ _ _ _ _ _ _ _ _ N I O Y T) as (post&P).
 exists (6*clock u+c). split.
 - change (6*clock u+c <= 23077+6*TariffFront.lab_price 3807 (budget k)). lia.
 - exists result,post,(labSem.ffi v). split;[|exact H].
   rewrite F in P. exact (eq_trans (Hs _) P).
Qed.
