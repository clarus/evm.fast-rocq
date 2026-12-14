(** Quantitative adaptation of Galette stack_to_labProof at the pinned revision. See stack.py. *)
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
From Candidate Require Import TariffStackPrice.
From Candidate Require Import TariffFlatLeaf.
Section FlattenCorrect.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).

Ltac hsplit H :=
  repeat match type of H with
         | context [match ?x with _ => _ end] =>
             let E := fresh "E" in destruct x eqn:E; cbn beta iota zeta in H; try discriminate H
         end.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.
Ltac len_tac :=
  timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
                                rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
  cbn [pc upd_pc set_pc labSem.code FST fst];
  match goal with
  | |- code_installed ?P ?L ?C =>
      match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
  end.

Ltac post_split :=
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac money_intro :=
  let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
  let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
  intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *; pose proof (evaluate_clock _ _ _ _ He) as StepClock.

Ltac tiny := apply small; [assumption|cbn [units];lia].
Lemma budget_FFI idx ptr len ptr2 len2 ret s : Charged (FFI idx ptr len ptr2 len2 ret, s).
Proof.
  money_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. unfold get_var in He.
  cbn [call_args] in Hca. repeat (apply Bool.andb_true_iff in Hca as [Hca ?]).
  repeat match goal with H : bool_decide (_ = _) = true |- _ => apply bool_decide_spec in H; subst end.
  pose proof Hs as Hs'. sr_destruct Hs'.
  destruct (FLOOKUP (regs s) (len_reg t1)) as [[w|]|] eqn:E1; try (injection He as <- <-; congruence).
  destruct (FLOOKUP (regs s) (ptr_reg t1)) as [[w2|]|] eqn:E2; try (injection He as <- <-; congruence).
  destruct (FLOOKUP (regs s) (len2_reg t1)) as [[w3|]|] eqn:E3; try (injection He as <- <-; congruence).
  destruct (FLOOKUP (regs s) (ptr2_reg t1)) as [[w4|]|] eqn:E4; try (injection He as <- <-; congruence).
  destruct (read_bytearray w2 (w2n w) (mem_load_byte_aux (memory s) (mdomain s) (be s))) as [bytes|] eqn:B1;
    [|injection He as <- <-; congruence].
  destruct (read_bytearray w4 (w2n w3) (mem_load_byte_aux (memory s) (mdomain s) (be s))) as [bytes2|] eqn:B2;
    [|injection He as <- <-; congruence].
  fl_norm Hci. ci_split.
  match goal with Hl : loc_to_pc n l (labSem.code t1) = SOME ?P |- _ => rename Hl into Hll end.
  set (ta := inc_pc (upd_reg (link_reg t1) (Loc n l) t1)).
  assert (Hst1 : forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + 1 + K) t1) =
                           labSem.evaluate (labSem.set_clock (labSem.clock t1 + K) ta)).
  { intros K. rewrite (lev_locvalue _ (link_reg t1) n l (n2w 0) [] 0); [|cbn; lia|eassumption].
    cbn [labSem.code labSem.set_clock]. rewrite Hll, lupd_reg_clock, linc_pc_clock.
    f_equal. f_equal. lia. }
  assert (Rta : forall k, k <> link_reg t1 -> labSem.regs ta k = labSem.regs t1 k).
  { intros k Hk. subst ta. cbn [inc_pc set_pc upd_reg labSem.set_regs labSem.regs].
    rewrite APPLY_UPDATE_THM. destruct (decide (link_reg t1 = k)); [congruence|reflexivity]. }
  assert (Hlink : labSem.regs ta (link_reg t1) = Loc n l).
  { subst ta. cbn [inc_pc set_pc upd_reg labSem.set_regs labSem.regs]. rewrite APPLY_UPDATE_THM.
    destruct (decide (link_reg t1 = link_reg t1)); [reflexivity|congruence]. }
  assert (Hstep2 : forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + 1 + K) ta) =
     match call_FFI (ffi s) (ExtCall idx) bytes bytes2 with
     | FFI_final outcome => (targetSem.Halt (FFI_outcome outcome), labSem.set_clock (labSem.clock t1 + 1 + K) ta)
     | FFI_return new_ffi new_bytes =>
         labSem.evaluate (labSem.mk_state
            (fun a0 => targetSem.get_reg_value (io_regs t1 0 (ExtCall idx) a0) (labSem.regs ta a0) Word)
            (fun n => io_fp_regs t1 0 n)
            (write_bytearray w4 new_bytes (memory s) (mdomain s) (be s))
            (mdomain s) (shared_mem_domain t1) (pc t1 + 1 + 1) (be s) new_ffi
            (shift_seq 1 (io_regs t1)) (cc_regs t1) (shift_seq 1 (io_fp_regs t1)) (cc_fp_regs t1)
            (labSem.code t1) (labSem.compile t1) (labSem.compile_oracle t1) (labSem.code_buffer t1)
            (labSem.clock t1 + K) (failed t1) (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1)
            (link_reg t1))
     end).
  { intros K. rewrite (lev_callffi _ idx (n2w 0) [] 0); [|cbn; lia|subst ta; cbn; eassumption].
    cbn [labSem.regs labSem.set_clock len_reg ptr_reg len2_reg ptr2_reg link_reg].
    change (len_reg ta) with (len_reg t1). change (ptr_reg ta) with (ptr_reg t1).
    change (len2_reg ta) with (len2_reg t1). change (ptr2_reg ta) with (ptr2_reg t1).
    change (link_reg ta) with (link_reg t1).
    rewrite (Rta _ (not_eq_sym Hl1)), (Rta _ (not_eq_sym Hl2)), (Rta _ (not_eq_sym Hl3)), (Rta _ (not_eq_sym Hl4)), Hlink.
    rewrite (sr_regs _ _ _ _ Hs E1), (sr_regs _ _ _ _ Hs E2), (sr_regs _ _ _ _ Hs E3), (sr_regs _ _ _ _ Hs E4).
    change (mem (labSem.set_clock (labSem.clock t1 + 1 + K) ta)) with (mem t1).
    change (mem_domain (labSem.set_clock (labSem.clock t1 + 1 + K) ta)) with (mem_domain t1).
    change (labSem.be (labSem.set_clock (labSem.clock t1 + 1 + K) ta)) with (labSem.be t1).
    change (labSem.code (labSem.set_clock (labSem.clock t1 + 1 + K) ta)) with (labSem.code t1).
    change (labSem.ffi (labSem.set_clock (labSem.clock t1 + 1 + K) ta)) with (labSem.ffi t1).
    rewrite Hmem, Hmd, Hbe, Hffi, B1, B2, Hll.
    destruct (call_FFI (ffi s) (ExtCall idx) bytes bytes2); [|reflexivity].
    apply (f_equal labSem.evaluate). apply state_eq_intro.
    all: try (cbn [labSem.clock labSem.set_clock]; lia).
    all: reflexivity. }
  destruct (call_FFI (ffi s) (ExtCall idx) bytes bytes2) as [new_ffi new_bytes|outcome] eqn:Ecf;
    injection He as <- <-.
  - set (t2 := labSem.mk_state
            (fun a0 => targetSem.get_reg_value (io_regs t1 0 (ExtCall idx) a0) (labSem.regs ta a0) Word)
            (fun n => io_fp_regs t1 0 n)
            (write_bytearray w4 new_bytes (memory s) (mdomain s) (be s))
            (mdomain s) (shared_mem_domain t1) (pc t1 + 1 + 1) (be s) new_ffi
            (shift_seq 1 (io_regs t1)) (cc_regs t1) (shift_seq 1 (io_fp_regs t1)) (cc_fp_regs t1)
            (labSem.code t1) (labSem.compile t1) (labSem.compile_oracle t1) (labSem.code_buffer t1)
            (labSem.clock t1) (failed t1) (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1)
            (link_reg t1)).
    exists (1 + 1), t2. split; [tiny|]. cbn [fc_post halt_view OPTION_MAP]. post_split; try reflexivity; try apply isPREFIX_REFL.
    + intros ck1. replace (labSem.clock t1 + (1 + 1) + ck1) with (labSem.clock t1 + 1 + (1 + ck1)) by lia.
      rewrite Hst1. replace (labSem.clock t1 + (1 + ck1)) with (labSem.clock t1 + 1 + ck1) by lia.
      rewrite Hstep2. reflexivity.
    + split; [cbn; lia|].
      subst t2. unfold state_rel. lab_cbn. stk_fields.
      refine (conj _ (conj _ (conj eq_refl (conj eq_refl (conj Hsmd (conj eq_refl (conj eq_refl (conj Hclk
        (conj Hcode (conj Hdom (conj Hsok (conj Hfail (conj Hl1 (conj Hl2 (conj Hl3 (conj Hl4 (conj Hlsr
        (conj _ (conj Hcc (conj Hal (conj Hsal (conj Hcb (conj Hcomp (conj Hco (conj Hcos (conj Hus
        (conj Hust (conj Hua Hgd)))))))))))))))))))))))))))).
      * intros k v Hk. rewrite FLOOKUP_DRESTRICT in Hk. destruct (classical_dec _) as [Hin|]; [|discriminate].
        rewrite (Hio k (ExtCall idx) 0 Hin). cbn [targetSem.get_reg_value].
        rewrite Rta by (intros ->; exact (Hlsr Hin)). exact (Hregs k v Hk).
      * intros k v Hk. discriminate Hk.
      * intros k i n0 Hk. unfold shift_seq. exact (Hio k i (n0 + 1) Hk).
  - exists (1 + 1), (labSem.set_clock (labSem.clock t1 + 1 + 0) ta). split; [tiny|]. cbn [fc_post halt_view].
    split.
    + replace (labSem.clock t1 + (1 + 1)) with (labSem.clock t1 + 1 + (1 + 0)) by lia.
      rewrite Hst1. replace (labSem.clock t1 + (1 + 0)) with (labSem.clock t1 + 1 + 0) by lia.
      rewrite Hstep2. reflexivity.
    + subst ta. cbn. exact Hffi.
Qed.


Lemma budget_ShMemOp op r0 ad0 s : Charged (ShMemOp op r0 ad0, s).
Proof.
  money_intro. destruct ad0 as [ad w]. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
  rewrite word_exp_addr in He.
  destruct (FLOOKUP (regs s) ad) as [[v|]|] eqn:Ead; try (injection He as <- <-; congruence).
  fl_norm Hci. ci_split. pose proof (sr_clock _ _ Hs) as Hc.
  destruct (clock s =? 0) eqn:Ec0.
  - injection He as <- <-. apply N.eqb_eq in Ec0. exists 0, t1. split; [tiny|].
    cbn [fc_post halt_view OPTION_MAP result_view]. post_split; try reflexivity; try apply isPREFIX_REFL.
    + intros ck1; rewrite N.add_0_r; reflexivity.
    + split; [|lia]. sr_destruct Hs. lab_cbn. stk_fields. exact Hffi.
  - apply N.eqb_neq in Ec0. pose proof (shm_sim op r0 ad w v s t1 r s2 Hs Ead He Hr) as Hok.
    unfold shm_ok in Hok. destruct r as [x|].
    + destruct x; try contradiction. destruct Hok as [Hsh Hf].
      exists 0, t1. split; [tiny|]. cbn [fc_post halt_view]. split.
      * rewrite N.add_0_r, lset_clock_same. rewrite (lev_shm _ op r0 (Addr ad w) [] 0); [|lia|eassumption].
        rewrite Hsh. reflexivity.
      * rewrite Hf. sr_destruct Hs. exact Hffi.
    + destruct Hok as (f & l' & t' & Hsh & Hsr & Hpc & Hcd & Hck & R1 & R2 & R3 & R4 & R5).
      exists 0, (set_io_fp_regs (shift_seq 1 (io_fp_regs t')) (set_io_regs (shift_seq 1 (io_regs t')) t')). split; [tiny|].
      cbn [fc_post halt_view OPTION_MAP]. post_split; try assumption.
      * intros ck1. rewrite (lev_shm _ op r0 (Addr ad w) [] 0); [|cbn; lia|eassumption].
        rewrite share_mem_op_set_clock, Hsh. cbn beta iota. rewrite lset_io_clock.
        cbn [io_fp_regs io_regs labSem.set_clock].
        change (labSem.clock (set_io_fp_regs (shift_seq 1 (io_fp_regs t')) (set_io_regs (shift_seq 1 (io_regs t')) t')))
          with (labSem.clock t').
        f_equal. f_equal. lia.
      * cbn. rewrite Hcd. apply isPREFIX_REFL.
      * split; [|exact Hsr]. cbn [pc set_io_fp_regs set_io_regs]. rewrite Hpc. cbn. lia.
Qed.


Lemma lev_install t w0 b l0 :
  labSem.clock t <> 0 -> asm_fetch t = SOME (LabAsm labLang.Install w0 b l0) ->
  labSem.evaluate t =
  match labSem.regs t (ptr_reg t), labSem.regs t (len_reg t), labSem.regs t (link_reg t) with
  | Word w1, Word w2, Loc n1 n2 =>
      match buffer_flush (labSem.code_buffer t) w1 w2, loc_to_pc n1 n2 (labSem.code t) with
      | SOME (bytes, cb), SOME new_pc =>
          let '(cfg, prog0) := labSem.compile_oracle t 0 in
          let new_oracle := shift_seq 1 (labSem.compile_oracle t) in
          match labSem.compile t cfg prog0, prog0 with
          | SOME (bytes', cfg'), Section_ k _ :: _ =>
              if andb (bool_decide (bytes = bytes')) ⌜FST (new_oracle 0) = cfg'⌝ then
                labSem.evaluate (labSem.mk_state
                       ((ptr_reg t =+ Loc k 0)
                          (fun a0 => targetSem.get_reg_value (cc_regs t 0 a0) (labSem.regs t a0) Word))
                       (fun n => cc_fp_regs t 0 n)
                       (mem t) (mem_domain t) (shared_mem_domain t) new_pc (labSem.be t) (labSem.ffi t)
                       (io_regs t) (shift_seq 1 (cc_regs t)) (io_fp_regs t)
                       (shift_seq 1 (cc_fp_regs t)) (labSem.code t ++ prog0) (labSem.compile t) new_oracle
                       cb (labSem.clock t - 1) (failed t) (ptr_reg t) (len_reg t) (ptr2_reg t)
                       (len2_reg t) (link_reg t))
              else (targetSem.Error, t)
          | _, _ => (targetSem.Error, t)
          end
      | _, _ => (targetSem.Error, t)
      end
  | _, _, _ => (targetSem.Error, t)
  end.
Proof. intros Hc Hf. rewrite labSem.evaluate_def, (proj2 (N.eqb_neq _ _) Hc), Hf. reflexivity. Qed.

Lemma budget_Install ptr len dptr dlen ret s : Charged (stackLang.Install ptr len dptr dlen ret, s).
Proof.
  money_intro. pose proof Hs as Hs'. sr_destruct Hs'.
  cbn [call_args] in Hca. repeat (apply Bool.andb_true_iff in Hca as [Hca ?]).
  repeat match goal with H : bool_decide (_ = _) = true |- _ => apply bool_decide_spec in H; subst end.
  rewrite evaluate_eqn in He. cbn [evaluate_body] in He. unfold get_var in He.
  apply Bool.not_true_iff_false in Hus. rewrite Hus in He.
  destruct (FLOOKUP (regs s) (ptr_reg t1)) as [[w1|]|] eqn:E1; try (injection He as <- <-; congruence).
  destruct (FLOOKUP (regs s) (len_reg t1)) as [[w2|]|] eqn:E2; try (injection He as <- <-; congruence).
  destruct (FLOOKUP (regs s) dptr) as [[w3|]|] eqn:E3; try (injection He as <- <-; congruence).
  destruct (FLOOKUP (regs s) dlen) as [[w4|]|] eqn:E4; try (injection He as <- <-; congruence).
  destruct (compile_oracle s 0) as [cfg [progs bm]] eqn:Eo.
  destruct (buffer_flush (code_buffer s) w1 w2) as [[bytes cb]|] eqn:Eb; [|injection He as <- <-; congruence].
  cbn beta iota zeta in He.
  destruct (compile s cfg progs) as [[bytes' cfg']|] eqn:Ec; [|injection He as <- <-; congruence].
  destruct progs as [|[k prog0] progs']; [injection He as <- <-; congruence|].
  destruct (andb (andb (bool_decide (bytes = bytes')) (bool_decide (bm = bm)))
            ⌜FST (shift_seq 1 (compile_oracle s) 0) = cfg'⌝) eqn:Econd; [|injection He as <- <-; congruence].
  injection He as <- <-.
  apply Bool.andb_true_iff in Econd as [Econd Ecfg]. apply Bool.andb_true_iff in Econd as [Ebytes _].
  apply bool_decide_spec in Ebytes. subst bytes'.
  fl_norm Hci. ci_split.
  match goal with Hl : loc_to_pc n l (labSem.code t1) = SOME ?P |- _ => rename Hl into Hll end.
  set (ta := inc_pc (upd_reg (link_reg t1) (Loc n l) t1)).
  assert (Hst1 : forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + 1 + K) t1) =
                           labSem.evaluate (labSem.set_clock (labSem.clock t1 + K) ta)).
  { intros K. rewrite (lev_locvalue _ (link_reg t1) n l (n2w 0) [] 0); [|cbn; lia|eassumption].
    cbn [labSem.code labSem.set_clock]. rewrite Hll, lupd_reg_clock, linc_pc_clock.
    f_equal. f_equal. lia. }
  assert (Rta : forall k0, k0 <> link_reg t1 -> labSem.regs ta k0 = labSem.regs t1 k0).
  { intros k0 Hk. subst ta. cbn [inc_pc set_pc upd_reg labSem.set_regs labSem.regs].
    rewrite APPLY_UPDATE_THM. destruct (decide (link_reg t1 = k0)); [congruence|reflexivity]. }
  assert (Hlink : labSem.regs ta (link_reg t1) = Loc n l).
  { subst ta. cbn [inc_pc set_pc upd_reg labSem.set_regs labSem.regs]. rewrite APPLY_UPDATE_THM.
    destruct (decide (link_reg t1 = link_reg t1)); [reflexivity|congruence]. }
  assert (Hsec : exists lines, prog_to_section (k, prog0) = Section_ k lines).
  { rewrite prog_to_section_eq. eauto. }
  destruct Hsec as [lines Hsec].
  destruct (compile_oracle s (0 + 1)) as [cfg1 [progs1 bm1]] eqn:Eo1.
  assert (Ecfg' : cfg1 = cfg').
  { apply bool_decide_spec in Ecfg. unfold shift_seq in Ecfg. rewrite Eo1 in Ecfg. exact Ecfg. }
  assert (Hcompile : labSem.compile t1 cfg (MAP prog_to_section ((k, prog0) :: progs')) = SOME (bytes, cfg')).
  { rewrite <- Ec, Hcomp. reflexivity. }
  set (NC := labSem.code t1 ++ MAP prog_to_section ((k, prog0) :: progs')).
  assert (Hstep2 : forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + 1 + K) ta) =
     labSem.evaluate (labSem.mk_state
        ((ptr_reg t1 =+ Loc k 0)
           (fun a0 => targetSem.get_reg_value (cc_regs t1 0 a0) (labSem.regs ta a0) Word))
        (fun n => cc_fp_regs t1 0 n)
        (mem t1) (mem_domain t1) (shared_mem_domain t1) (pc t1 + 1 + 1) (labSem.be t1) (labSem.ffi t1)
        (io_regs t1) (shift_seq 1 (cc_regs t1)) (io_fp_regs t1)
        (shift_seq 1 (cc_fp_regs t1)) NC (labSem.compile t1) (shift_seq 1 (labSem.compile_oracle t1))
        cb (labSem.clock t1 + K) (failed t1) (ptr_reg t1) (len_reg t1) (ptr2_reg t1)
        (len2_reg t1) (link_reg t1))).
  { intros K. rewrite (lev_install _ (n2w 0) [] 0); [|cbn; lia|subst ta; cbn; eassumption].
    cbn [labSem.regs labSem.set_clock ptr_reg len_reg link_reg labSem.code_buffer labSem.code
         labSem.compile_oracle labSem.compile].
    change (ptr_reg ta) with (ptr_reg t1). change (len_reg ta) with (len_reg t1).
    change (link_reg ta) with (link_reg t1).
    rewrite (Rta _ (not_eq_sym Hl2)), (Rta _ (not_eq_sym Hl1)), Hlink.
    rewrite (sr_regs _ _ _ _ Hs E1), (sr_regs _ _ _ _ Hs E2).
    change (labSem.code_buffer ta) with (labSem.code_buffer t1). rewrite <- Hcb, Eb.
    change (labSem.code ta) with (labSem.code t1). rewrite Hll.
    change (labSem.compile_oracle ta) with (labSem.compile_oracle t1).
    rewrite Hco. cbn beta. rewrite Eo. cbn beta iota zeta.
    change (labSem.compile ta) with (labSem.compile t1). rewrite Hcompile.
    cbn [List.map]. rewrite Hsec. cbn beta iota.
    match goal with |- context [@bool_decide (bytes = bytes) ?d] =>
      replace (@bool_decide (bytes = bytes) d) with true by (symmetry; apply bool_decide_spec; reflexivity) end.
    match goal with |- context [@bool_decide (FST ?X = cfg') ?d] =>
      replace (@bool_decide (FST X = cfg') d) with true
        by (symmetry; apply bool_decide_spec; unfold shift_seq; cbn beta; rewrite Eo1; cbn; exact Ecfg') end.
    cbn [andb]. apply (f_equal labSem.evaluate). apply state_eq_intro.
    all: try (cbn [labSem.clock labSem.set_clock]; lia).
    all: try reflexivity.
    subst NC. cbn [List.map]. rewrite Hsec. reflexivity. }
  set (t2 := labSem.mk_state
        ((ptr_reg t1 =+ Loc k 0)
           (fun a0 => targetSem.get_reg_value (cc_regs t1 0 a0) (labSem.regs ta a0) Word))
        (fun n => cc_fp_regs t1 0 n)
        (mem t1) (mem_domain t1) (shared_mem_domain t1) (pc t1 + 1 + 1) (labSem.be t1) (labSem.ffi t1)
        (io_regs t1) (shift_seq 1 (cc_regs t1)) (io_fp_regs t1)
        (shift_seq 1 (cc_fp_regs t1)) NC (labSem.compile t1) (shift_seq 1 (labSem.compile_oracle t1))
        cb (labSem.clock t1) (failed t1) (ptr_reg t1) (len_reg t1) (ptr2_reg t1)
        (len2_reg t1) (link_reg t1)).
  (* facts about the new code *)
  pose proof (Hcos 0) as Hc0. rewrite Eo in Hc0. destruct Hc0 as [Hc0e Hc0d].
  assert (Hlok : labels_ok (MAP prog_to_section ((k, prog0) :: progs'))).
  { apply prog_to_section_labels_ok. split; [|exact Hc0d].
    unfold is_true in *. rewrite EVERY_Forall in Hc0e |- *. eapply Forall_impl; [|exact Hc0e].
    intros [n1 p1] Hx. cbn zeta. apply Bool.andb_true_iff in Hx as [Hx Hx']. apply Bool.andb_true_iff in Hx as [_ Hx].
    rewrite Hx, Hx'. reflexivity. }
  destruct (labels_ok_imp _ Hlok) as (Hlok1 & Hlok2 & _).
  exists (1 + 1), t2. split; [tiny|]. cbn [fc_post halt_view OPTION_MAP]. post_split; try reflexivity.
  - intros ck1. replace (labSem.clock t1 + (1 + 1) + ck1) with (labSem.clock t1 + 1 + (1 + ck1)) by lia.
    rewrite Hst1. replace (labSem.clock t1 + (1 + ck1)) with (labSem.clock t1 + 1 + ck1) by lia.
    rewrite Hstep2. reflexivity.
  - subst t2 NC. cbn. apply isPREFIX_iff. eexists; reflexivity.
  - split; [cbn; lia|].
    assert (Hus' : ~ use_stack s) by (rewrite Hus; discriminate).
    subst t2. unfold state_rel. lab_cbn. stk_fields.
    refine (conj _ (conj _ (conj Hmem (conj Hmd (conj Hsmd (conj Hbe (conj Hffi (conj Hclk
      (conj _ (conj _ (conj _ (conj Hfail (conj Hl1 (conj Hl2 (conj Hl3 (conj Hl4 (conj Hlsr
      (conj Hio (conj _ (conj Hal (conj Hsal (conj eq_refl (conj Hcomp (conj _ (conj _ (conj Hus'
      (conj Hust (conj Hua Hgd)))))))))))))))))))))))))))).
    + (* regs *)
      intros n0 v0 Hn0. rewrite FLOOKUP_UPDATE in Hn0. rewrite APPLY_UPDATE_THM.
      destruct (decide (ptr_reg t1 = n0)) as [<-|Hne]; [injection Hn0; auto|].
      rewrite FLOOKUP_DRESTRICT in Hn0. destruct (classical_dec _) as [Hin|]; [|discriminate].
      rewrite (Hcc n0 0 Hin). cbn [targetSem.get_reg_value].
      rewrite Rta by (intros ->; exact (Hlsr Hin)). exact (Hregs n0 v0 Hn0).
    + intros n0 v0 Hn0. discriminate Hn0.
    + (* code *)
      intros n0 p0 Hn0. rewrite lookup_union in Hn0.
      destruct (lookup n0 (code s)) as [p1|] eqn:Eold.
      * injection Hn0 as <-. destruct (Hcode n0 p1 Eold) as (Hca1 & pc1 & Hci1 & Hl1').
        split; [exact Hca1|]. exists pc1. subst NC.
        split; [apply code_installed_APPEND, Hci1|apply loc_to_pc_APPEND, Hl1'].
      * change (lookup n0 (insert k prog0 (fromAList progs'))) with (lookup n0 (fromAList ((k, prog0) :: progs'))) in Hn0.
        rewrite lookup_fromAList in Hn0.
        assert (Hin0 : In (n0, p0) ((k, prog0) :: progs')) by (apply ALOOKUP_In; exact Hn0).
        split.
        { unfold is_true in Hc0e. rewrite EVERY_Forall, List.Forall_forall in Hc0e.
          specialize (Hc0e _ Hin0). cbn in Hc0e. apply Bool.andb_true_iff in Hc0e as [Hc0e _].
          apply Bool.andb_true_iff in Hc0e as [Hc0e _]. exact Hc0e. }
        destruct (code_installed_prog_to_section _ n0 p0 (conj Hlok Hn0)) as (pc1 & Hci1 & Hl1').
        assert (Hnm : ~ MEM n0 (MAP Section_num (labSem.code t1))).
        { intros Hm. unfold is_true in Hm. rewrite MEM_In in Hm.
          assert (Hd : domain (code s) n0) by (rewrite Hdom; apply IN_set; exact Hm).
          apply domain_lookup in Hd. destruct Hd as [? Hd]. congruence. }
        assert (Hlines : EVERY (sec_label_ok n0)
                  (append (FST (flatten true p0 n0 (stack_alloc.next_lab p0 2) [] [])))).
        { unfold is_true in Hlok1. rewrite EVERY_Forall, List.Forall_forall in Hlok1.
          specialize (Hlok1 (prog_to_section (n0, p0)) (in_map _ _ _ Hin0)).
          rewrite prog_to_section_eq in Hlok1. cbn [sec_labels_ok] in Hlok1.
          apply EVERY_Forall in Hlok1. apply Forall_app in Hlok1 as [Hlok1 _].
          apply EVERY_Forall. exact Hlok1. }
        exists (LENGTH (FLAT (MAP (FILTER (negb ∘ is_Label) ∘ Section_lines) (labSem.code t1))) + pc1).
        subst NC. split.
        { apply code_installed_append2 with (k := n0). repeat split; assumption. }
        { rewrite (loc_to_pc_append2 _ _ _ _ _ (conj Hnm (conj Hsok Hl1'))). f_equal. lia. }
    + (* domain *)
      subst NC. change (insert k prog0 (fromAList progs')) with (fromAList ((k, prog0) :: progs')).
      rewrite domain_union, domain_fromAList, Hdom. apply set_ext. intros x. cbn beta.
      rewrite map_app, MAP_prog_to_section_Section_num.
      split; intros Hx.
      * apply IN_set. apply in_app_iff. destruct Hx as [Hx|Hx].
        -- left. apply IN_set in Hx. exact Hx.
        -- right. unfold is_true in Hx. rewrite MEM_In in Hx. exact Hx.
      * apply IN_set in Hx. apply in_app_iff in Hx as [Hx|Hx].
        -- left. apply IN_set. exact Hx.
        -- right. unfold is_true. rewrite MEM_In. exact Hx.
    + (* sec_labels_ok *)
      subst NC. unfold is_true in *. rewrite EVERY_Forall in Hsok, Hlok1 |- *. apply Forall_app. auto.
    + (* cc_regs *)
      intros k0 n0 Hk. unfold shift_seq. exact (Hcc k0 (n0 + 1) Hk).
    + (* compile_oracle *)
      apply functional_extensionality. intros n0. unfold shift_seq. rewrite Hco. reflexivity.
    + (* oracle properties *)
      intros k0. unfold shift_seq. exact (Hcos (k0 + 1)).
Qed.



End FlattenCorrect.
