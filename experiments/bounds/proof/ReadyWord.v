From Galette Require Import Base Classical.
From Stdlib Require Import Setoid.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.examples.machine_code.hoare_triple Require Import set_sep.
From Galette.HOL.src.finite_maps Require Import finite_map alist sptree.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.HOL.src.floating_point Require Import binary_ieee machine_ieee.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.semantics Require fpSem.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.encoders.asm Require asmSem.
From Galette.cakeml.compiler.backend Require Import backend_common labLang.
From Galette.cakeml.compiler.backend.semantics Require Import labSem labProps.
From Galette.cakeml.compiler.backend Require Import stack_to_lab.
From Galette.cakeml.compiler.backend Require Import stackLang.
From Galette.cakeml.compiler.backend Require wordLang stack_alloc stack_remove stack_names
  stack_rawcall data_to_word bvl_to_bvi.
From Galette.cakeml.compiler.backend.semantics Require wordSem targetSem backendProps.
From Galette.cakeml.compiler.backend.semantics Require Import stackSem stackProps.
From Galette.cakeml.compiler.backend.proofs Require stack_allocProof stack_removeProof
  stack_namesProof stack_rawcallProof word_gcFunctions.
From Galette.cakeml.compiler.backend.proofs Require lab_filterProof.
Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
  mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


From Candidate Require Import FlattenSupport.

From Galette.cakeml.compiler.backend.proofs Require data_to_word_gcProof.
From Candidate Require Import Physical Installed.
From Candidate Require Needed.
From Candidate Require WStartup.
From Galette.cakeml.compiler.backend Require Import wordConvs.
Import stack_removeProof (init_prop).
Import wordSem (space_left).
Section InitDependencies.
Context {a:N} {c ffi_t:Type}.
Local Opaque stackSem.evaluate.
Theorem available sc dc mh sp off bm cd (t : labSem.state a c ffi_t) save dsp co :
 requirements sc dc mh sp off bm cd t save dsp co ->
 exists s si, full_make_init sc dc mh sp off bm cd t save dsp co = (s,SOME si).
Proof.
 intros
  (Hg & Hcode & Hor & Hfail & Hmem & Hmh & Hlink & Hpc & Hio & Hcc & Hmd & Hsmd & Hgood & Horgood & Hsp & Hsave & R4 & R3 & R2 & R1 & R0 & HB).
 set (ggc := is_gen_gc (data_to_word.gc_kind dc)).
 set (jp := stack_to_lab.jump sc).
 set (f := reg_names sc).
 set (cd1 := stack_alloc.compile dc (stack_rawcall.compile cd)).
 set (cd2 := stack_remove.compile jp off ggc mh sp bvl_to_bvi.InitGlobals_location cd1).
 set (cd3 := fromAList (stack_names.compile f cd2)).
 set (co1 := (I ## (MAP (@stack_alloc.prog_comp a) ## I)) ∘ co).
 set (co2 := (I ## (MAP (stack_remove.prog_comp jp off sp) ## I)) ∘ co1).
 set (co3 := (I ## (stack_names.compile f ## I)) ∘ co2).
 set (s3 := make_init cd3 co3 (MAP (stack_names.find_name f) [2;3;4]) save t).
 set (s2 := stack_namesProof.make_init f (fromAList cd2) co2 s3).
 set (s1 := stack_removeProof.make_init_any ggc mh bm dsp co1 jp off sp (fromAList cd1) s2).
 assert (HD : stack_removeProof.discharge_these jp off ggc mh sp bvl_to_bvi.InitGlobals_location co1 cd1 s2).
 { apply initialization_discharge; assumption. }
 assert (HP : stack_removeProof.propagate_these s2 bm dsp).
 { apply memory_assumption_propagates; assumption. }
 destruct (Needed.make_init_run jp off ggc mh sp bvl_to_bvi.InitGlobals_location co1 cd1 s2 bm dsp (conj HD HP)) as (si & Hsi & u & EU & HU).

 exists (stack_allocProof.make_init dc (fromAList cd) co s1),si. change ((stack_allocProof.make_init dc (fromAList cd) co s1,
   stack_removeProof.make_init_opt ggc mh bm dsp co1 jp off sp (fromAList cd1) s2) =
   (stack_allocProof.make_init dc (fromAList cd) co s1, SOME si)).
 rewrite Hsi. reflexivity.
Qed.
Local Lemma drop_last_one : forall (xs : list (word_loc a)) n,
 LENGTH xs = N.succ n -> DROP n xs = [LAST xs].
Proof.
 induction xs as [|x xs IH]; intros n HL; [rewrite LENGTH_length in HL; cbn in HL; lia|].
 destruct xs as [|y ys].
 - assert (n=0) by (rewrite LENGTH_length in HL; cbn in HL; lia); subst; reflexivity.
 - assert (HN : n <> 0) by (rewrite LENGTH_length in HL; cbn in HL; lia).
   cbn [DROP]; rewrite (proj2 (N.eqb_neq n 0) HN).
   cbn [LAST]; apply IH; rewrite !LENGTH_length in HL |- *; cbn [length] in HL |- *; rewrite !Nat2N.inj_succ in HL |- *; lia.
Qed.
Local Lemma init_state_from_prop (ac : asm_config a) k dc cd wo so
 (s : stackSem.state a c ffi_t) gen mh dsp lim tl :
 4 < k -> good_dimindex a -> init_prop gen mh dsp lim s ->
 stackSem.bitmaps s = n2w 4 :: tl -> space_left (stackSem.data_buffer s) = dsp ->
 (forall n, let '((bm0,cfg),progs) := wo n in
  EVERY (fun y => post_alloc_conventions k (SND (SND y))) progs /\
  EVERY (fun y => flat_exp_conventions (SND (SND y))) progs /\
  EVERY (fun y => negb (wordLang.raise_stub_location =? FST y)) progs /\
  EVERY (fun y => negb (wordLang.store_consts_stub_location =? FST y)) progs /\
  (n = 0 -> bm0 = LENGTH (stackSem.bitmaps s))) ->
 so = (fun n => let '((bm0,cfg),progs) := wo n in
  let '(progs,(fs,bm)) := word_to_stack.compile_word_to_stack ac false k progs (Nil,bm0) in
  (cfg,(progs,append (FST bm)))) ->
 WStartup.init_state_ok ac k (stack_allocProof.make_init dc cd so s) wo.
Proof.
 intros HK HG HP HB HD HO HS; unfold init_prop in HP.
 destruct HP as (curr & other & bm & len & HP).
 destruct HP as (Hcurr & Hnext & Htrig & Hend & Hother & Hbm & Hlen & Hprog & Halloc & Hglob & Hgreal & Hhand & Hgen & Hcb & Hce & Hbb & Hbe & Hrest).
 destruct Hrest as (Hlim & Hcb0 & Hdb0 & Hus & Hst & Hr & Hb & Hstk & HotherEq & Hal & Hlast & Hspace & HstackBound & Hheap & Hmem).
 unfold stack_allocProof.make_init, WStartup.init_state_ok.
 cbn [stackSem.store stackSem.memory stackSem.mdomain stackSem.code_buffer stackSem.data_buffer
 stackSem.set_compile_oracle stackSem.set_compile stackSem.set_gc_fun stackSem.set_use_stack stackSem.set_use_alloc stackSem.set_code
 stackSem.use_stack stackSem.use_alloc stackSem.use_store stackSem.gc_fun stackSem.compile_oracle stackSem.bitmaps
 stackSem.regs stackSem.stack stackSem.stack_space].
 rewrite Hdb0, HD; cbn [LENGTH length]; repeat match goal with |- _ /\ _ => split end; try assumption; try lia; try reflexivity.
 - unfold good_dimindex in HG; unfold dimindex in *; lia.
 - apply data_to_word_gcProof.gc_fun_ok_word_gc_fun.
 - rewrite HB; cbn [isPREFIX]; apply andb_true_intro; split; [apply bool_decide_spec; reflexivity|reflexivity].
 - rewrite (drop_last_one _ _ Hspace), Hlast; reflexivity.
 - unfold pred_set.IN, FDOM; rewrite Hhand; discriminate.
Qed.


Local Lemma init_state_opt (ac : asm_config a) k dc cd wo so gen mh bm tl dsp co jump off sp code0
 (s : stackSem.state a c ffi_t) t :
 4 < k -> good_dimindex a -> bm = n2w 4 :: tl ->
 (forall n, let '((bm0,cfg),progs) := wo n in
  EVERY (fun y => post_alloc_conventions k (SND (SND y))) progs /\
  EVERY (fun y => flat_exp_conventions (SND (SND y))) progs /\
  EVERY (fun y => negb (wordLang.raise_stub_location =? FST y)) progs /\
  EVERY (fun y => negb (wordLang.store_consts_stub_location =? FST y)) progs /\
  (n = 0 -> bm0 = LENGTH bm)) ->
 so = (fun n => let '((bm0,cfg),progs) := wo n in
  let '(progs,(fs,bm)) := word_to_stack.compile_word_to_stack ac false k progs (Nil,bm0) in
  (cfg,(progs,append (FST bm)))) ->
 stack_removeProof.make_init_opt gen mh bm dsp co jump off sp code0 s = SOME t ->
 WStartup.init_state_ok ac k (stack_allocProof.make_init dc cd so t) wo.
Proof.
 intros HK HG HB HO HS ET; unfold stack_removeProof.make_init_opt in ET.
 destruct (stackSem.evaluate _) as [[r|] s0]; [discriminate|].
 destruct (classical_dec _) as [HP|HP]; [|discriminate].
 injection ET as <-; eapply init_state_from_prop; try eassumption; reflexivity.
Qed.
(*! HOL "cakeml/compiler/backend/proofs/stack_to_labProofScript.sml" "IMP_init_state_ok" *)
Theorem IMP_init_state_ok : forall (ac : asm_config a) kkk (bitmaps : list (word a)) t
 word_oracle stack_oracle scc dc max_heap stk stoff p6 (lab_st : labSem.state a c ffi_t) save_regs data_sp fmis xxx,
 4 < kkk /\ bitmaps = n2w 4 :: t /\ good_dimindex a /\
 (forall n, let '((bm0,cfg),progs) := word_oracle n in
  EVERY (fun y => post_alloc_conventions kkk (SND (SND y))) progs /\
  EVERY (fun y => flat_exp_conventions (SND (SND y))) progs /\
  EVERY (fun y => negb (wordLang.raise_stub_location =? FST y)) progs /\
  EVERY (fun y => negb (wordLang.store_consts_stub_location =? FST y)) progs /\
  (n = 0 -> bm0 = LENGTH bitmaps)) /\
 stack_oracle = (fun n => let '((bm0,cfg),progs) := word_oracle n in
  let '(progs,(fs,bm)) := word_to_stack.compile_word_to_stack ac false kkk progs (Nil,bm0) in
  (cfg,(progs,append (FST bm)))) /\
 full_make_init scc dc max_heap stk stoff bitmaps p6 lab_st save_regs data_sp stack_oracle = (fmis,SOME xxx) ->
 WStartup.init_state_ok ac kkk fmis word_oracle.
Proof.
 intros ac k bm tl wo so sc dc mh stk off p6 lab_st sr dsp fmis xxx (HK & Hbm & Hdim & HO & HS & HI).
 unfold full_make_init in HI; cbv zeta in HI.
 pose proof (f_equal snd HI) as ET; cbn [snd] in ET.
 pose proof (f_equal fst HI) as HF; cbn [fst] in HF; rewrite <- HF.
 unfold stack_removeProof.make_init_any; rewrite ET.
 eapply init_state_opt; eassumption.
Qed.

End InitDependencies.
