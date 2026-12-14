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

From Candidate Require Import Geometry InitKnown Prepared.
From InitE.InitE Require Import Parameters SourceSemantics.
Section Run.
Context {c ffi_t:Type}.
Local Abbreviation st := (state 64 c ffi_t).
Local Open Scope word_scope.
Local Opaque evaluate.
Local Theorem IMP_code_rel : forall jump off k gen_gc max_heap start (code1 : list (N * prog 64)) code2,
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

Definition resident (s x:st) :=
 mdomain x = ordinaryDomain UNION free /\
 sh_mdomain x = sh_mdomain s /\
 (forall a, mdomain x a -> stackSem.memory x a = stackSem.memory s a) /\
 be x = be s /\ ffi x = ffi s /\
 FLOOKUP (store x) CurrHeap = SOME (Word lo) /\
 FLOOKUP (store x) HeapLength = SOME (Word (n2w ((stackStart-sourceBase)/2))) /\
 LENGTH (stack x) = stackCells.
Theorem reached jump off0 gen0 k start coracle code0 (s2:st) bitmaps0 data_sp si :
 discharge_these jump off0 gen0 mh k start coracle code0 s2 /\
 propagate_these s2 bitmaps0 data_sp ->
 FLOOKUP (regs s2) 2 = SOME (Word lo) ->
 FLOOKUP (regs s2) 3 = SOME (Word mid) ->
 FLOOKUP (regs s2) 4 = SOME (Word hi) ->
 make_init_opt gen0 mh bitmaps0 data_sp coracle jump off0 k (fromAList code0) s2 = SOME si ->
 resident s2 si.
Proof.
 intros
    ((Hev & Horc & Hco & Hcode & Hk8 & H1 & Hfsr & Hus & Hust & Hua & Hmh) & Hg &
     ptr2 & ptr3 & ptr4 & bmp & R2 & R3 & R4 & M0 & M1 & M2 & M3 & M4 & Hcbb & Hle & Ha2 & Ha4 & Hab & HL & Hmem) L M H E.
  enough (D : init_pre gen0 mh bitmaps0 data_sp k start s2).
  { assert (Herr : lookup stack_remove.stack_err_lab (code s2) = SOME (stack_remove.halt_inst (n2w 2))) by (rewrite Hcode, sptree.lookup_fromAList;reflexivity).

    pose proof (init_code_thm gen0 mh k bitmaps0 data_sp s2 jump off0 (fromAList code0) coracle
     (conj (proj1 (proj2 D)) (conj (IMP_code_rel jump off0 k gen0 mh start code0 (code s2) (conj Hev Hcode))
      (conj Hco (conj Horc (conj Herr Hmh)))))) as G.
    unfold make_init_opt in E.
    destruct (evaluate (stack_remove.init_code gen0 mh k,s2)) as [[q|] t] eqn:Ev;[contradiction|].
    destruct (classical_dec _) as [X|X];[|discriminate].
    injection E as <-.
    destruct G as ((w2&w3&w4&R&AL&Out2&T&AH&Lt&Out4&Out3&J)&Rel&F&Init&Dom&Sh&Mem).
    rewrite L in R;injection R as <-. rewrite H in T;injection T as <-. rewrite M in J;injection J as <-.
    specialize (Out3 Geometry.range).
    destruct Init as (x&y&b&n&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Size&_).
    unfold read_pointers in Size. rewrite L,M,H in Size.
    cbn [THE wordSem.theWord] in Size.
    rewrite limits in Size. cbn [stack_heap_limit_ok] in Size.
    destruct Size as (HLn&_&Sz). rewrite Geometry.bytes in HLn.
    split.
    - unfold init_reduce;cbv zeta;cbn [mdomain].
      rewrite (FAPPLY_SOME _ _ _ Out2),(FAPPLY_SOME _ _ _ Out3). exact territory.
    - split;[symmetry;exact Sh|]. split.
      + intros a Ha; symmetry. exact (proj1 (fun2set_eq _ _ _) Mem a Ha).
      + split.
        * exact (proj1 (proj2 (proj2 (proj2 (evaluate_consts _ _ _ _ Ev))))).
        * split;[exact F|]. split.
          -- rewrite <- (sr_k2 _ _ _ _ _ Rel);exact Out2.
          -- split;[exact HLn|symmetry;exact Sz]. }
  { split; [rewrite Hcode, sptree.lookup_fromAList; reflexivity|].
    split; [|exact Hmh].
    exists ptr2, ptr3, ptr4, bmp.
    do 21 (split; [assumption|]).
    replace (ptr4 - ptr2) with (- n2w 1 * ptr2 + ptr4) by wring. exact Hmem. }
Qed.
End Run.
