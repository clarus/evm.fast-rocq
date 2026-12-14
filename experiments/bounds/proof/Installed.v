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

From Candidate Require Import Physical.
From Candidate Require SafeStack Needed Stub RawBar.
Section Installation.
Context {a:N} {c ffi_t:Type}.
Definition requirements sc dc mh sp off bm cd (t : labSem.state a c ffi_t) save dsp (co:N -> c * (list (N * prog a) * list (word a))) :=
 good_dimindex a /\
 labSem.code t = stack_to_lab.compile sc dc mh sp off cd /\
 labSem.compile_oracle t = (fun n => let '(cfg,(ps,_)) := co n in
   (cfg, compile_no_stubs (reg_names sc) (stack_to_lab.jump sc) off sp ps)) /\
 ~ failed t /\ memory_assumption (reg_names sc) bm dsp t /\
 stack_remove.max_stack_alloc <= mh /\ ~ (link_reg t IN save) /\ pc t = 0 /\
 (forall k i n, k IN save -> io_regs t n i k = NONE) /\
 (forall k n, k IN save -> cc_regs t n k = NONE) /\
 (forall x, x IN mem_domain t -> w2n x MOD (dimindex a DIV 8) = 0) /\
 (forall x, x IN shared_mem_domain t -> w2n x MOD (dimindex a DIV 8) = 0) /\
 good_code sp cd /\ (forall n, good_code sp (FST (SND (co n)))) /\ 10 <= sp /\
 EVERY (fun r => bool_decide (stack_names.find_name (reg_names sc) (r+sp-2) IN save)) [2;3;4] /\
 stack_names.find_name (reg_names sc) 4 = len2_reg t /\
 stack_names.find_name (reg_names sc) 3 = ptr2_reg t /\
 stack_names.find_name (reg_names sc) 2 = len_reg t /\
 stack_names.find_name (reg_names sc) 1 = ptr_reg t /\
 stack_names.find_name (reg_names sc) 0 = link_reg t /\
 BIJ (stack_names.find_name (reg_names sc)) UNIV UNIV.
Theorem install sc dc mh sp off bm cd (t : labSem.state a c ffi_t) save dsp co :
 requirements sc dc mh sp off bm cd t save dsp co ->
 let gen := is_gen_gc (data_to_word.gc_kind dc) in
 let jp := stack_to_lab.jump sc in
 let f := reg_names sc in
 let cd1 := stack_alloc.compile dc (stack_rawcall.compile cd) in
 let cd2 := stack_remove.compile jp off gen mh sp bvl_to_bvi.InitGlobals_location cd1 in
 let s := FST (full_make_init sc dc mh sp off bm cd t save dsp co) in
 exists si s2 s3 u,
     s = stack_allocProof.make_init dc (fromAList cd) co si /\
     RawBar.LST s /\
     si = RawBar.tr (compile si) (gc_fun si) dc (regs si) (stack_allocProof.make_init dc (fromAList (stack_rawcall.compile cd)) co si) /\
     stack_removeProof.state_rel jp off sp si u /\
     code s2 = fromAList cd2 /\
     evaluate (stack_remove.init_code gen mh sp,s2) = (NONE,u) /\
     clock s2 = labSem.clock t /\
     (forall n, FST (SND (co n)) = [] -> FST (SND (compile_oracle s2 n)) = []) /\
     (~use_alloc s2 /\ ~use_store s2 /\ ~use_stack s2 /\
        compile s2 = (fun cfg => compile s3 cfg ∘ stack_names.compile f)) /\
     s3 = stack_namesProof.rename_state (compile s3) f s2 /\
     state_rel s3 t /\ loc_to_pc 0 0 (labSem.code t) = SOME (pc t).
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
 assert (Es1 : s1 = si).
 { unfold s1, stack_removeProof.make_init_any. rewrite Hsi. reflexivity. }
 assert (Hct : labSem.code t = MAP prog_to_section (stack_names.compile f cd2)) by exact Hcode.
 assert (HL : labels_ok (labSem.code t)).
 { rewrite Hcode. apply good_code_label_pres; exact Hgood. }
 assert (HD2 : ALL_DISTINCT (MAP FST cd2)).
 { pose proof (proj1 (proj2 (labels_ok_imp _ HL))) as H.
   rewrite Hct, MAP_prog_to_section_Section_num, map_fst_names in H. exact H. }
 assert (Hca : EVERY (fun p => call_args p (ptr_reg t) (len_reg t) (ptr2_reg t) (len2_reg t) (link_reg t))
   (MAP SND (stack_names.compile f cd2))).
 { rewrite <- R1, <- R2, <- R3, <- R4, <- R0.
   apply (stack_namesProof.stack_names_call_args f cd2 (stack_names.compile f cd2)). split; [reflexivity|].
   apply (stack_removeProof.stack_remove_call_args jp off ggc mh sp bvl_to_bvi.InitGlobals_location cd1 cd2). split; [reflexivity|].
   apply (stack_allocProof.stack_alloc_call_args (stack_rawcall.compile cd) dc). rewrite stack_rawcallProof.stack_alloc_call_args.
   exact (proj1 (proj2 (proj2 Hgood))). }
 assert (HSR : state_rel s3 t).
 { unfold s3. apply state_rel_make_init. split.
   - intros n p Hlook. unfold cd3 in Hlook. rewrite lookup_fromAList in Hlook. split.
     + pose proof Hca as Hc. apply EVERY_Forall in Hc. rewrite Forall_map, Forall_forall in Hc.
       apply ALOOKUP_MEM in Hlook. unfold is_true in Hlook; rewrite MEM_In in Hlook. exact (Hc (n,p) Hlook).
     + rewrite Hct. apply code_installed_prog_to_section. split; [rewrite <-Hct; exact HL|exact Hlook].
   - split; [exact Hfail|]. split.
     + rewrite Hor. apply functional_extensionality; intros n.
       unfold co3,co2,co1. destruct (co n) as [cfg [ps bms]]. reflexivity.
     + split.
       * intros k. unfold co3,co2,co1. destruct (co k) as [cfg [ps bms]] eqn:Ek.
         cbn [PAIR_MAP I].
         pose proof (Horgood k) as Hk. rewrite Ek in Hk; cbn [FST SND] in Hk.
         rewrite <- R1, <- R2, <- R3, <- R4, <- R0. apply oracle_labels_call_args; exact Hk.
       * assert (Hinj : forall x y, stack_names.find_name f x = stack_names.find_name f y -> x = y).
         { intros x y Hxy. exact (proj2 (proj1 HB) x y (conj Logic.I Logic.I) Hxy). }
         split; [rewrite <- R0, <- R2; intros E0; apply Hinj in E0; discriminate|].
         split; [rewrite <- R0, <- R1; intros E0; apply Hinj in E0; discriminate|].
         split; [rewrite <- R0, <- R4; intros E0; apply Hinj in E0; discriminate|].
         split; [rewrite <- R0, <- R3; intros E0; apply Hinj in E0; discriminate|].
         split; [exact Hlink|]. split.
         -- unfold cd3. rewrite domain_fromAList, Hct, MAP_prog_to_section_Section_num.
            apply set_ext; intros n. apply MEM_set.
         -- split; [exact (proj1 (labels_ok_imp _ HL))|].
            split; [exact Hio|]. split; [exact Hcc|]. split; [exact Hmd|]. split; [exact Hsmd|exact Hg]. }



 exists si,s2,s3,u.
 split.
 - rewrite <- Es1; reflexivity.
 - split.
   + change (RawBar.LST (stack_allocProof.make_init dc (fromAList cd) co s1)).
     unfold RawBar.LST. change (LENGTH (stack s1) * (dimindex a DIV 8) < dimword a).
     apply stack_removeProof.make_init_any_stack_limit.
   + split.
     * rewrite <- Es1. apply (Stub.alloc_back (stack_rawcall.compile cd) co s1 dc).
       split;[apply stack_removeProof.make_init_any_use_stack|].
       split;[apply stack_removeProof.make_init_any_use_store|].
       split;[apply stack_removeProof.make_init_any_use_alloc|].
       split;[apply stack_removeProof.make_init_any_code|].
       apply stack_removeProof.make_init_any_compile_oracle.
     * split;[exact HU|]. split;[reflexivity|]. split;[exact EU|]. split;[reflexivity|].
       split.
       -- intros n E. change (MAP (stack_remove.prog_comp jp off sp)
            (MAP stack_alloc.prog_comp (FST (SND (co n)))) = []).
          rewrite E;reflexivity.
       -- split;[repeat split;try discriminate;reflexivity|].
          split.
          ++ symmetry. apply (SafeStack.rename_back f cd2 co2 s3).
             split;[discriminate|]. split;[discriminate|]. split;[discriminate|].
             split;[exact HB|]. split;[exact HD2|]. split;reflexivity.
          ++ split;[exact HSR|].
             rewrite Hct, Hpc. unfold cd2, stack_remove.compile, stack_remove.init_stubs, stack_names.compile.
             cbn [MAP stack_names.prog_comp APPEND]. rewrite prog_to_section_eq at 1. rewrite ltp_cons. reflexivity.
Qed.
End Installation.
