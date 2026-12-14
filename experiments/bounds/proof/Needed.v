From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.num.extra_theories Require Import bit.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.HOL.src.finite_maps Require sptree.
From Galette.HOL.examples.machine_code.hoare_triple Require Import set_sep.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require Import backend_common stackLang.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.semantics Require wordSem.
From Galette.cakeml.compiler.backend.semantics Require Import stackSem stackProps.
From Galette.cakeml.compiler.backend Require stack_remove.
From Galette.cakeml.semantics Require ast.
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.


From Galette.cakeml.compiler.backend.proofs Require Import stack_removeProof.
Section Start.
Context {a:N} {c ffi_t:Type}.
Local Open Scope word_scope.
Local Theorem IMP_code_rel : forall jump off k gen_gc max_heap start (code1 : list (N * prog a)) code2,
  EVERY (fun '(n, p) => andb (reg_bound p k) (stack_num_stubs <=? n + 1)) code1 /\
  code2 = fromAList (stack_remove.compile jump off gen_gc max_heap k start code1) ->
  code_rel jump off k (fromAList code1) code2.
Proof.
  intros jump off k gen_gc max_heap start code1 code2 [Hev ->]. split.
  - intros n p Hl. rewrite sptree.lookup_fromAList in Hl |- *.
    pose proof (ALOOKUP_In _ _ _ Hl) as Hin.
    unfold is_true in Hev. rewrite EVERY_Forall, Forall_forall in Hev.
    specialize (Hev _ Hin). cbv beta iota in Hev. apply andb_true_iff in Hev as [Hb Hs].
    apply N.leb_le in Hs. unfold stack_num_stubs in Hs.
    split; [exact Hb|]. unfold stack_remove.compile. rewrite ALOOKUP_APPEND, ALOOKUP_init_stubs by lia.
    rewrite ALOOKUP_prog_comp, Hl. reflexivity.
  - rewrite !sptree.domain_fromAList. unfold stack_remove.compile.
    rewrite map_app, MAP_FST_prog_comp. apply set_ext; intros x.
    unfold pred_set.UNION, pred_set.INSERT, pred_set.IN, pred_set.EMPTY.
    unfold stack_remove.init_stubs. cbn [map fst app MEM].
    unfold is_true. rewrite !orb_true_iff, !bool_decide_spec. tauto.
Qed.
Theorem make_init_run : forall jump off gen_gc max_heap k start coracle code0 (s2 : state a c ffi_t) bitmaps0 data_sp,
  discharge_these jump off gen_gc max_heap k start coracle code0 s2 /\
  propagate_these s2 bitmaps0 data_sp ->
  exists s1, make_init_opt gen_gc max_heap bitmaps0 data_sp coracle jump off k (fromAList code0) s2 = SOME s1 /\
             exists t, evaluate (stack_remove.init_code gen_gc max_heap k,s2) = (NONE,t) /\
                       state_rel jump off k s1 t.
Proof.
  intros jump off gen_gc max_heap k start coracle code0 s2 bitmaps0 data_sp
    ((Hev & Horc & Hco & Hcode & Hk8 & H1 & Hfsr & Hus & Hust & Hua & Hmh) & Hg &
     ptr2 & ptr3 & ptr4 & bmp & R2 & R3 & R4 & M0 & M1 & M2 & M3 & M4 & Hcbb & Hle & Ha2 & Ha4 & Hab & HL & Hmem).
  enough (D : init_pre gen_gc max_heap bitmaps0 data_sp k start s2).
  { assert (Herr : lookup stack_remove.stack_err_lab (code s2) = SOME (stack_remove.halt_inst (n2w 2))) by (rewrite Hcode, sptree.lookup_fromAList;reflexivity).
    pose proof (evaluate_init_code gen_gc max_heap bitmaps0 data_sp k start s2 jump off coracle (fromAList code0)
      (conj D (conj Hco (conj Horc (conj
        Herr
        (IMP_code_rel jump off k gen_gc max_heap start code0 (code s2) (conj Hev Hcode))))))) as H.
    destruct (evaluate (stack_remove.init_code gen_gc max_heap k,s2)) as [[q|] t]; [contradiction|].
    destruct H as (u&E&R&_). exists u. split;[exact E|]. exists t;auto. }
  { split; [rewrite Hcode, sptree.lookup_fromAList; reflexivity|].
    split; [|exact Hmh].
    exists ptr2, ptr3, ptr4, bmp.
    do 21 (split; [assumption|]).
    replace (ptr4 - ptr2) with (- n2w 1 * ptr2 + ptr4) by wring. exact Hmem. }
Qed.
End Start.
