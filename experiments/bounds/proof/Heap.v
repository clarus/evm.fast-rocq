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

From Candidate Require Import Physical Installed Geometry Reached Prepared.
From Candidate Require Needed.
From InitE.InitE Require Import SourceSemantics Parameters.
Section HeapFacts.
Context {c ffi_t : Type}.
Local Opaque stackSem.evaluate.
Definition reflects (t:labSem.state 64 c ffi_t) (x:stackSem.state 64 c ffi_t) :=
 mdomain x = ordinaryDomain UNION free /\
 sh_mdomain x = shared_mem_domain t /\
 (forall a, mdomain x a -> stackSem.memory x a = labSem.mem t a) /\
 stackSem.be x = labSem.be t /\ stackSem.ffi x = labSem.ffi t /\
 FLOOKUP (store x) CurrHeap = SOME (Word lo) /\
 FLOOKUP (store x) HeapLength = SOME (Word (n2w ((stackStart-sourceBase)/2))) /\
 LENGTH (stack x) = stackCells.
Definition positioned f (t:labSem.state 64 c ffi_t) :=
 read_reg (stack_names.find_name f 2) t = Word lo /\
 read_reg (stack_names.find_name f 3) t = Word mid /\
 read_reg (stack_names.find_name f 4) t = Word hi.
Theorem held sc dc sp off bm cd (t : labSem.state 64 c ffi_t) save dsp co :
 requirements sc dc InitKnown.mh sp off bm cd t save dsp co ->
 positioned (reg_names sc) t ->
 reflects t (FST (full_make_init sc dc InitKnown.mh sp off bm cd t save dsp co)).
Proof.
 set (mh:=InitKnown.mh).
 intros
  (Hg & Hcode & Hor & Hfail & Hmem & Hmh & Hlink & Hpc & Hio & Hcc & Hmd & Hsmd & Hgood & Horgood & Hsp & Hsave & R4 & R3 & R2 & R1 & R0 & HB) (W2&W3&W4).
 set (ggc := is_gen_gc (data_to_word.gc_kind dc)).
 set (jp := stack_to_lab.jump sc).
 set (f := reg_names sc).
 set (cd1 := stack_alloc.compile dc (stack_rawcall.compile cd)).
 set (cd2 := stack_remove.compile jp off ggc mh sp bvl_to_bvi.InitGlobals_location cd1).
 set (cd3 := fromAList (stack_names.compile f cd2)).
 set (co1 := (I ## (MAP (@stack_alloc.prog_comp 64) ## I)) ∘ co).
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


 assert (L : FLOOKUP (regs s2) 2 = SOME (Word lo)).
 { unfold s2,s3. rewrite initial_renamed_regs by (exact HB || simpl;tauto). rewrite <-W2. reflexivity. }
 assert (M : FLOOKUP (regs s2) 3 = SOME (Word mid)).
 { unfold s2,s3. rewrite initial_renamed_regs by (exact HB || simpl;tauto). rewrite <-W3. reflexivity. }
 assert (H : FLOOKUP (regs s2) 4 = SOME (Word hi)).
 { unfold s2,s3. rewrite initial_renamed_regs by (exact HB || simpl;tauto). rewrite <-W4. reflexivity. }
 pose proof (reached jp off ggc sp bvl_to_bvi.InitGlobals_location co1 cd1 s2 bm dsp si
   (conj HD HP) L M H Hsi) as D.
 assert (Es1 : s1 = si) by (unfold s1, stack_removeProof.make_init_any;rewrite Hsi;reflexivity).
 change (reflects t (stack_allocProof.make_init dc (fromAList cd) co s1)).
 rewrite Es1. exact D.
Qed.
End HeapFacts.
