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

From Candidate Require Import Physical Installed.
From Candidate Require Needed.
Import stack_removeProof (init_prop, get_stack_heap_limit, read_pointers, make_init_opt).
Section Dependencies.
Context {a:N} {c ffi_t:Type}.
Local Opaque stackSem.evaluate.
Definition status s bm gen mh dsp lim :=
 bitmaps (s:stackSem.state a c ffi_t) = bm /\ init_prop gen mh dsp lim s.
Lemma status_opt gen mh bm dsp co jp off sp code0 s u :
 make_init_opt gen mh bm dsp co jp off sp code0 s = SOME u ->
 status u bm gen mh dsp (get_stack_heap_limit mh (read_pointers s)).
Proof.
 unfold make_init_opt. destruct (evaluate _) as [[r|] t]; [discriminate|].
 destruct (classical_dec _) as [HP|HP];[|discriminate].
 intro H;injection H as <-. split;[reflexivity|exact HP].
Qed.
Definition pointers f (t : labSem.state a c ffi_t) :=
 (wordSem.theWord (read_reg (stack_names.find_name f 2) t),
 (wordSem.theWord (read_reg (stack_names.find_name f 3) t),
 wordSem.theWord (read_reg (stack_names.find_name f 4) t))).
Lemma initial_pointers f cd co cd3 co3 save (s:labSem.state a c ffi_t) :
 BIJ (stack_names.find_name f) UNIV UNIV ->
 read_pointers (stack_namesProof.make_init f cd co
   (make_init cd3 co3 (MAP (stack_names.find_name f) [2;3;4]) save s)) = pointers f s.
Proof.
 intros P. unfold read_pointers.
 rewrite !initial_renamed_regs by (exact P || simpl;tauto). reflexivity.
Qed.
Theorem profile sc dc mh sp off bm cd (t : labSem.state a c ffi_t) save dsp co :
 requirements sc dc mh sp off bm cd t save dsp co ->
 exists s si,
 full_make_init sc dc mh sp off bm cd t save dsp co = (s,SOME si) /\
 s = stack_allocProof.make_init dc (fromAList cd) co si /\
 status si bm (is_gen_gc (data_to_word.gc_kind dc)) mh dsp (get_stack_heap_limit mh (pointers (reg_names sc) t)).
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


 exists (stack_allocProof.make_init dc (fromAList cd) co s1),si.
 split.
 - change ((stack_allocProof.make_init dc (fromAList cd) co s1,
   stack_removeProof.make_init_opt ggc mh bm dsp co1 jp off sp (fromAList cd1) s2) =
   (stack_allocProof.make_init dc (fromAList cd) co s1, SOME si)).
   rewrite Hsi. reflexivity.
 - split.
   + assert (Es1 : s1 = si) by (unfold s1, stack_removeProof.make_init_any;rewrite Hsi;reflexivity).
     rewrite Es1;reflexivity.
   + pose proof (status_opt _ _ _ _ _ _ _ _ _ _ _ Hsi) as D.
     unfold s2,s3 in D. rewrite initial_pointers in D by exact HB. exact D.
Qed.
End Dependencies.
